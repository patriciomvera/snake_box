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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27744ed89df03b218143038ae689b33bb44f18eee89a3246448f81d8899f246448b891f03b21b1457343e7891a0f9a266c5470b990ef646583bc899720dc0e944c995aa12143208a8107562732263cf39092a3cea262cad70f4a2b5c32e858b0f8a0f5a260cd191a5d12fe6b181ed1ac912ee2fb85f9080112de4ba894487ef16e42d883f7093f2d9c2f7449d95ae19743c9449b886e102a249c8ed15b1121e21c840a890b2b543e685610de20f82241c21b15ad11de4e88b9b13a9116678d82171e39113673d83611cf90f2e56a8641079511267268e6288873aec10a8ebc880b3cf4202443b92ea105e17f838088272d2423244118e8e2b521f2c3e51e8d10161f28f44880727744ed8ae6880329f453b8ae687fb119c596845e87f717ac5b285ec87ef16c42dc85ea87eb2a7453e87c9157d0fce4e78bb113a50f861f08ad487e3161c29e43ef88e60fb60bc846287d71b6430c43e988e6118a1f3c17908d10f967a082231e850f8e37a86f303a50f8654083df8c821cfa1ebc78d17261e4a1eac5e516ea179a1e9c7c50b1617921e7c6f10dda074a1e6cb4b07050f2e56a8a81142a1cfc37886ed0756074c40989cc878f22045cf887e86fb0df456c43c58f8a1e321e1cad50dd22a0439f43bd9192074a1ddc43908761a9a1dac63d0d4d0eae4ca899703a50e26449888d03b10de6485837886170c2c18681d086fb062c4748379921e07621bac6b117021aaa1b9cb330e3d0dc6246845e86d7117c1b2c307060a07420c5cad911ca062c47442f985f60be40e8436385960b440ea434d9ec63dca138c2711b8d0d0e1388dc4868309c46e1433d84e2370219dc2711b7d096612c8cde8673096466e432184b2336a18ec25919b10c6612c8cd684bf097c668431784be333a18ac25f19990c4e12f8cca8623097c664426184c232ca184c26119610bc61308cae85df098465642e784c232aa172c0b519450b261448c58858b0a2462b42c18512315215bc28918a50ad60598c3684f709ec61342b184f6309213ec27d18310a3613e8c1684cb3024146826517f50a7e1468bf6853b2b3c3154293872a0e0a148c30103a10a1e300860315cd09e66ec88191bb509c66dd81f51b79099e6178c3100db154c0368ad880ef15a403b8ad484c3329c0f98ca884bf33143218cc684bb32d458a8cb684b3334c1068cd484a3325c64a8b0f18e502d605a8c85192502d614880b50512316c1358c4d050e30f413d8c2d04be0974130826704e209641288f711ede2ef2128c2511795096612c8bd884e309c45f1426784ce2fc2130c2611801097612e8c1084bf09e460f40b5851209ac059827b04fa31bc6388c5f18b231246258c411872309c60c829304ca097c5fc8bfb17ea2fa405a8be6852730242f18c0485230a2413580b31902320c639828f18d631646258c37185e2c0c618428f98e631745868c5e851b0a345f281ef17cd0a3612f8be88513313c1048c5084d702cc1438c3a81670a24146826b04ca097c6058c0d180a2fe45fd8bf517d202cc5f3428d84fa306a144c27b18510a1e143827d04f23072143c27b185509f66098207182909ee61081f1184509e612e826b181d0976130825d17fd0986133826117dd099e138826717c109c613882791ede3db45dd427984a22f22138c25917ad09ae12e826517f90976130825d17d90986133826117bd099e133826b1eda3dac5dc426b84a22f1a133c25917a9099612e825f17d50976130825d17b9098613082651ed63da45db426584a22f12130c25917a5097e12e8bdb04be09847b38f65176509861288bc084bf09645e7425d84ba097c7b48f671769097e1288bc284bb2f4412ccad1179909465668bbe847b00245af800a846700245ae800a844700245ad800a842f00245ac800a842b00245a7800a8427002459c800a8423001457b8006841b001457a8006841300145798006840f0014578800683eb0004577800283e70004576800283e30004575800283df0004574800283b32b4c5678ae283ab2b445668ae083a72b3c5698ade83a32b345688adc839f2ac400541cd944a002a0e4ca23001506ce510800a834f20b400341a39056001a0cec829000d062e4128006830f208c003417d9042001a0b0c81f000d057e40e800682a7206c003414f8fd2000a09fc7e3000504ee3eb800a8257195c00341298caa001a093c653000d04963268006822b192c00341138c92001a088c647000d040e322800681f7185400140f98c22000a07bc583000d03d62bf800681e315ec00340ed8af2001a075c577000d03a62ba800681cf15cc00340e18a6a000a06dc5330005034e298800281a314b400140cd8a52001a065c527000d031e29280068187146c00340c18a32001a05fc4df000502ee26c8002816b134400140b3899e000a055c007099a001204fc0070996001204ec0070992001204dc007098e0012044c007098a0012041c0030982000203dc003097e0002038c00309760002035c44d0011015e1dd800880a70a3c0024051851a0012027c287000901360768004809703ac002404581120012021c0830009010602b8000807f014c000403980a20002019c04d0009008e0028023000d007e002801f000d006e002801b000d00660028019000d005e00080170005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x43c67a457985c6226c45282d90af1177636181670bb916ce56b86690f8a16843c443eb8cce262c0f9863d0c420faa2d4c7d50c5d099613286fa851b0994644828d0b663272173c26505ce16a4645477388b216c23b8c6d10ded1dbe7758ef68ecf3ba477b47659da23b7a3b1ced11db91d8674f83428eab39e474747519cee3a3a3a3ce791d191d1673b8e8c8e833934732473f9c4a38ea399ce271c751cc67138e3c8e530c8470842719b1609c2393cd8d04e11c866b08d748e0f35846bb47039a6e3522059c0b31a4d1bfe0598d248df7322417342658df6099463246fb98c231da164cf4b05910ce67a482c8862f3d2c7a742c19e923d3a13dc27b1a1d0a7e13d8d0c816709ec0598d1084fb0a7c67b427b8df609f419c8317058209ec66046fb853e33ea37cc29f19f10b267a682c887cb3cfc1f245b19e5e16c237bcf2d0b6117f679585fc8daf3ca42fe44599e0a1162368cf0308b116d677f85c88b073bf42c143439d5a0d0a1a0ceab0681110e75484430b6a3ad2221c4431d811b3670b85d984f2380a190cdd706410c766ea831c862b374c18a45c59b9e0c4a13cc33b0bb217146e682791bb917162e28dea8bb337d46fb42719b3a09c2177cd9b05dd0ade6cc82b68b8f3654158433b8d8e0cec2e38d930bb2368a2e3c5c71b611b1e6be86bd9ace1aee6a886b19a761a9669686a19a2e0c666818311821e33c2173cc9b0519043e2d9810f06320c4465c8c9905cd043e0878ce48b67321c2d4cc6118e9099e5fa8266869b2fcc13342c9869a0b242d48f5885930b247b0434d869a16cc2d48f568b670b247af445988b23c642d98f0e88b3116479145c98b923c5c2d98f0c8b93116479045838b063c542d98f0a8b07116478f4343868616d475c434388863b121a0c3410b6a3ada1a0c4431d850cf619e85b51d650cf62218ebe86430c8419e82791bc90cf62e28df2864337d46ff431d863a0c8413c8de2864317146f8431d9bea37f218ac315063a09e46f0431d8b8a37ba18acdf51bf50c4e189831504f2377a18ac5c51bd90c4e6fa8df884e309c418985d91b550c4e2e38db885df0d0c17785d91b510bbe2e38db6856f0d0415b85d91b4d0ade2e38db485630cf415885d91b490ac62e38db2853f0a7c19082c1197a0c5214fc10f19d10a36146831d06260bbc65d428d821e339a133c2b70b06099c158828d053e172234ecf11142e3c4a267c91d099d0dae244836a8d2712341b542e59cf639f429882e48d2307d441d88130fd91a2656b87c5051115de0fa85768d0b2b5c550828885fb00d417e44df83e201d402c44dd93b6277426f84dc899b1644266443b92fe10ea341c1f107e10fd611e83f48d03173c5b585d48cfb04c4588813287af0f5c56b408b8412022a337c74515a919b63a18ad48caf1d0456a465583ea1fb2329c2231525193611984a08c971e3c56b464991d62b62323c8e715b1098e0fa82628c8b23a456c40c583e60312197c32f15b118c61988ad88c5b0cd456c462b86662b620edc1db15a907760ee8ad48c47077c56a461784662aca30ac23d157d18463c88ad68c1b07c429e460b8f262b5a303c78d15ad0bc63c48ad685830bc41608c9f0c0b32542fd8c968c072b5c3c58b890f1d180668986bd1a2917fe48a891b15cd17262e48c068b6316c479b45fd8b623cd2133c2671865160e2c18c428bc700d401982a88bc3358c3a88d648bbf39ec4888e7c80a30a9c02882a88bbb1b2c0b781d9042207522eccda10496367a2d7cd711ae6358c6b28d57166a353a184ce29112a38aa172c91715cd0b1639f8ad4856b0e04585838a851f1f143c442898b4a1e22135c30b08d10986486890915cd092e3e58ad704961f3c56a425f8c821a9a12ec109090509660f784e0816b22dc45981d281670974184825904be09ec6618261058a0ad405a80b304d60a246518ca5051e0b9462f8c970b5e30c2172cc3718960b9462f8c970bb23102172cc59188e315c6368c7d190a323a15ac2b518ce0b941288c78858b0b9412882c518fa324405a8ca48613043c676425d99fe33f4184825d19dd0c2613d8cbf062e0ce413ec10f19d509ee18485dd04fa324413d82c518fd177665082c184fa3214646427d84f631ec63c828f04ca318a13dc265056a31a2132c2c10bba177c13d827d0b9209922efc267186917762c18c448b93300c28a8c048b8f36b41098dae8b8b379c1088de88b6b3abc4bf8eb08b673c1c2168f088b633ccc23a8f308b533d4c1198f5485933d6c11e8f5c858b0ad463682c90b0609ac62442b5858a16a413382b48b53160c623410f99c2043c671459b95aa19043df87448b0730fc03b8c408aff388c71b8e390afb38a47158e1d168638522bdcad50c821efc1e1457983b208240ea45778502098a2bac7ff135a05f42b9c1a3110115c63558553019a07622b7c0ed01ee179a2b4c8e315b1154e35381110d5514fe17182d903a914d63e6863b0d4d012e56a804b0a6701cc0ea45319cf639f4226891d15b10bf60b7812c85230bf414841e183c22b52297c437082914b63e285e48a57040c09286a88a5317a428285278bea0762292c425020a103228dc1e7019e071a28ccad911d22e6447545058bd203a42f244f386c60aa2275c8e515b111be23784688097075c0ee804b09c707a40ea44df8c16183457344dd93c2) (ReplayFast.packedGroup 6 0x1b7436f86d310c5230e36d85490f951a464c486909143230c4504b6b913614fc4528a9084db0bac1368576943b287456c47d791661f5a358c6f90d61195e32b8ad496bf3a6c51e4b5d8a261a9a5adc7bf10352d66288881a96a702640e84b518fb2189c4d34b4f82fa07625a6c2cd055d2d265298a4a9687380470449eb85ce0c4426089ea96833a1451bca37167b3a5c221484f909e2b5259cc6e70dca074a599ce29168638aa528c79314a1132e41c84ca88cb11845a68464965725d44884b1792ea179258ac975129a2512587cad705e22ddc3084b0d8ab6217a585cd571ad9138e0f384e296130bd4581c47308d12c0631b8a150d522e243564af7917e230c0e945af9ae616bc6a68d5695eb261c3ec89d495e7139c12c4a9395262b5a578c2ab16760aa2577c0510bc60752576ca351db12bae3d089f70c2d2ba659d863095c715340ec45ad8b5a16ac0e94ae18a8e1fdc0e94adf86a22d041a749d193ae2e044e84add8f3e15442e64ac195822b5a56dc6e91502295a566c91f0fb22b2e103836903a92b2640a8654958f298c52b4ac5819208dc0df4ac3874e21523f0c8370fc12b063df87a6957f261c53f8a568f471e743d18130957738547198e35061238042e348a18b3e228255cc2e9012a0ec44e34ab39a2634540b3816f03a9149e2f98526956304bc0268130955b144c2f448498f8a212254dc47308ca119c0c282f8952b3214128497b88e225ea549c5a507892a4610681d895071f0c3f04a6595b2299c4db4a5f95b226843234a5d95ae1664550860294b3162c3054a558d3a23a2529c9e90ec12946763833d93d20cf22c1c69d0b05110e4f484428df30d3437c45c59202171218ac90106290c76480831c8e532404394427d869a09f213dc34d04f50ac61a6890104ce0ac23c3c267069a24043c346c7869a099c3634a4f84ce0d3448083131c891766133834d0bb10c461a6826706210b9e1a6826705cd09461a6826704a11c0e05987028ee71a743b945b58d3a16d2526cec70ec9292e7638762947b27a41a0434393d23a841a14a379d8e3b3251acec71d9d28be2c8859503a5037e06f80c4851f0a3c56b4a29897e35c2512c09b0a0e14a2511c1d90fb220344e94a218dca1b9c3df8641029e074c41180bb04bd246e409891a943b191c5ca8644943722ec45e81d2941f38a42bc8e2a940f358c1018d6487db12341f64a0195aa2a04320866e93fb31742c78c5e851b2b64729844d05190b3e212810908190b3616682cf15c9200e401832900da13aa4facad70c0e18442d083e28caf195c5c582c493db20c441a81d28393072426746ff873a0f361e6838481670d3437f80b313d7259468040b3853e02ca1a6ccb501ae32da133c34d0076099a4f4cea512c23a8a4f3c60119dd279644285530711272e03b8567069d05f60be89d4938f0e641c649c38bd603042f249bf8be6156c2f749b795b2200c4dac55109d526865b58492933f07642848528933b17cc2ad85ea9323158434149618752258456c498f8ace0f524c1c1130d5105f60be89cc93030ec415a497b891611a23f7c7ef0ca903c607880e70bcd0a3672d8e6f1d0909962b082c484a30994128828c92cb344c0ae8d1492c739ec1b78e7c92b318dc4ea81290d5d255616083388187097c32080c2929334e46a0492b95aa18d433781270d5d24a607581d8924f11c4234491d9ac61d6c6b244d19cf6134473e40f5892603d4275491b8fe6195248acd130d863452061c0c30d5d244e4bf89118a26220a484ce731d1124066e482771b9523ee0f881d091e30e641c148ed9dca3bca474c7710b6a0f9436b82c1080a0ce2272c4e504b104ae09581150cdd239e2f78b710bd1239608488e3883e1032468c5f30aba17aa467c181119b11cc23048b995b2200453a84ea9143158c30648958a0e1aac06385e88fdb1f643f648798fb62b5243ac81d0695219e3ce849c90c7117c42fc48d15a9215e047809303a109de401827715b121562128037054d213e0ed8b1903b921360e9882304b121263ce88478cba1e52421ca17081d121e0808486905b12341fe482b8cd604241784829891a0fba413ca6108ea0fb2412ca1504bd13a62748258904719a433381d2904319ac206481f820a074240ec0770bc9206e43f888302be15c2405c6630cc2074a402cad90a9229d43fecad910021eda3fcc1d90712203444447ed935a26ac3fe87e98c4e07623f1c9891316074a3f0c7f50ca91f6e2ad874f0cdb10445c1866c8faf26243eb47d993be27840ec46918fea1a420f0cad50c462c1c0f047d78fee1a423e8c40d16461052141c28304c51f3e0c9819103a108fe118823f0c951f2e2ce860c8f87263c4c881d2829f04fc0a789cc8f773a24745844d1cde394472d47b795b2252c27547a795ae19a42d682f0867b3b2c753833c8f273a0474947919cae39aa3c6ce2f1c891e1e13c8e188b8f381470c45c58b8e17123becd691afd1bee6b48d848d8f0c646a946bd9a7a354a35dcd3d1ab10c461888d2e8d6333cc68545d9821e341219dccf31a090c4e15886cd1c610ac613c85d91c3509e613c82b106260cec6e8427984f2381a158c6a505621b1c6cb46a58d421af46c046a18c5e1aec6b5462f86321ac46aa431986321a9469f431986221a84698431185ce0c6468d42e7821e0c44683410f85ce))) (q (q (ReplayFast.packedGroup 6 0x133a656ccad0b8932e66398cef190a32de30289ea996b277c40689d6996702ac04d809f14450a263e082889963226c16c8caf8b8a14cc656cc8b0ef92cce6158b33157532ae2d3809505e131262448c489953361c5f24ca786de2a42652c39b1901328e03a81da97fb3474613429185222ff2650c46b08d1327e2ee8d14993b38cc6154287850e1f6216ac2d51799326e0c2818903a132663738990992738547008e670efa171455d8c2b1cb61eec7378b5f15da3b9477985b50ee630bc4aa8c2d0bfa160c7788ee31daa28dc648ce85191231d2647c5831de616d461e4199833206b42314b1183822c440e14c8d976631fa5aec7c516b921c61d882c310ee21c41a5807707a5322e26086bc991333bc73d8e7d12c60da448f8ab319061df42e285c717d61e32548c91f1521304e60981da98b3298462c4b4f81862d3a299cd131a2a2acc1048c5084ff0d541a8827f0a65321e6c182b6990731cc64286050d8d320611c8bd898ff0abc57e82ac969f25645a74c7d8ece2bb463dc8ed186931e62a6851901ee17fc09d85d098ef0c141414c759cba39bc5db8c3f1d0930ee61d81d09187158c4614b8d8f8a0a3c5c6860698e3171c3c6480982c2054c24946158f8e18523f7c8090fdd31a662d8c6898df203444d888098db061c2b44c6b95ae2fe45f84c5f9706317a630cd0118c131a662f8c5c98cf25fc62e4c618bb23182632c3790a9a1462611c5511845318e17f882c987b1dcc2fe8c3c86d339ec1b48e7c97ab22bc5ea49299256166c0be89290589318626089e713d5317e04d809f189531764ce899e959739ec73e89631596134262dc089013a312a4c8c5471321316640084ea98af1fdc409865498ab1b0c5804c5386de0752628c6c30d96076206fc0c901bd313e3e28c1a989b242c60e8ae316e3149c512850716e217ba625c7d913ae11dc406863903b1031606480c498930bfc1fe4c478182031c35548cd85ea23324c1c1271305308661081d8988307cc31e8c4116a530c6618878c988b05844e94c43910a2d9c4444c41939a20641314c3f889a394261ecc2f185a255261dc3650aed2f5e7708ee317ad30e661c8bb3055d30e60358bb315ca015c1c54c3785fe26024f5c7d113fa27aa61ac4c714a91e365e4878c8e832f243a04c3397921122618c9fd0fa21e1a363c9fd0fa21b1a2ecc9fd0bb113063e884c08e071f4438140b38fa202cc69b8d4a985f131c1f24c2d898e1012615cbc91c9130a63e88d34984f1f446994c259792392a611c95b1171308640687f916ce221260fc81713ad2cc62338b3108c1307631b89e117392d365d98b4c9837162c4bc88d1133d30661ce885485631f445e489fd05621e346058a4e982f2fe44314c1587fa06141b2481b8a26141440d45018a02139237dc6fb056d304e32186a6982325d45564c0f8ac2300a606c50517c1302e5998e14898f131c79c8a8b1e75131e2638ad494532b64455894d0c891f46694817b1a551bae21287d083072b546a78d5b145105ee0c18ad70dd605ec56a437185fe0dc24fac7c513e930262468926980f00d41688af089e700d427945738a2615ca602caed1dc9300e41d883d03a5207e086881e960f1df42e2435386a62c1c1aa4c019a7212fc6a08b0a834f05840d389d08ae725fc1d88a15101a27442b94a9593fa2a525ffc09f013620343ec89d087df123417683ee97fb07445fdc0750695249e17f892697f31b6436d81d297ef2b644a5849297eb10942074ae195b2297c5708518973b274c5ce89d497e70434082830a84bb2b5c1158ad7030209725d9c39117652a461b4891915212fc656b879f0c052fbe56b86dd0c052fb615b8d6d1b052fae7148be996d638aa5f3c2bd05550ade52682b68b8b29342e24be5949a0bba393ca4d0e4d2f8e5268270856329341584787949a1e1a527ca4d149d2c562c68b1495232a440ea4be192ea206a020cad70cce1a2201fc03f00820d2a4a4cd710b5e17844a44bdf8a1a16525acc83d16b12f7628987c50aa52f6e212882097b311b432648d991b223544d149cf939a2eb44e74bd789b23bc25eaca61157d126e2978b1f09352b8e5718ad897a72a8436e8848978b2f142064bd18c7a1aba5dac5630bc92b8e571837c92172b644858bb4979f2a8456d4bcd83d607945724bcb83c2079c0254a4d9b2208ec6c7427b949a09ec5938d0884f709ec6904b279a2634545938d00979339041818e3e8b2b16542744bc785ea23c25e2c10910422b5a06fc17501bd2f0e17c88cc9783269c5cb89aa977f16742d081d2977b0ba41d88baa97770e7c3224a87950e18523f9c7f3016a19525dcc51317512ede7428e870bbe399c3c84bb58ffe297a5d9c39b15c92ec656b822d012a120a5d5c39507152ea63e6825e973f25e44c74b3595b218ac582862c8e4311c423247078e421c1c6b18d651ab6353c59a8d4c972b252c45a89449727004400b829105022e461d8834a94971f442978415142e206a43ac48d10e928d61a18a34862b0d0c52542b7856e0c52526c27b1a4528d651a8a4c864328d476d431d863a24041908e1297170c747074b81863a38325bbce9d14792d4e04b8b528d8b113456c84d10d921b141724b5181122d42541c07b1505072609481c894b32b5c3e28a58944b0224512491b9062246a489c3b11225218e4338ad68dbf) (ReplayFast.packedGroup 6 0x200456b825d119e2d4c27581f30a8e27b2242c8230ed2133205fcad50c822a040a78ad704ba310424281d3017602fc5d44b4d85fe2b543208a61169a31e41fe817b030206240c2881915162b5c13187bf03a20b140f7855b0ac21f8c4ea8d030fb121960448b70824710dc0698ad5142e31dc6248a611a3a324c3df8ce50a26162c64c8bdf137e1f0c5ad897f0876048c446857110ca341a091c489086e285c6218819007e048a649cad704ba025c0914b5b8f7e220c5ad83891042107c6494d1d906220d41e78d1d0a26264468d4d1d95ae09745a981f31322074a68dc9ed104614d225bc5a5096d34664f889db1359345e63a8b769a0b34143754c0d8f8a25d46064cc58f8a3312688cb8b1c41343e56b810917612a1e3df86690a1a097a4bbca9f12ee2a1a686c10d08191f863f187e103a5341667980d31a0a3432622c7d9188a2f02686c83305fe20b45254c458fb218f46224d0599e6034c50b8ad51a0a1a44671892995aa0bfc64c8823125134160698d0519e5341e54188229a0b20cc6248a4a9a071efc5ed80c299c729846714cf58c82030c35786bf03b1328e3b4868081bf041406f4c938c6a14ac354812917810f9e23982ed07cd311630d8bc3988a07625a6c47514c2119221ac823086a074a069cc1901a510d628887bf04bd10be55881d4824710942068525021a0d9414181d081a733cc06981218f3e1094167840d10422fcc36f8a5881a7034c679812305fe399c677827d04f602cc69c8d450e0e10ac7488a950d623bec2128e01142e0b3c20685250dd620846bc8d0119b60cec6138d411aba16bc6548b810242043417f842b142e10bc21a8283091207440c487c50a260eec3218bb915aa073465141219dc213645dc8ad51a9e05e425f8c09091a04846008b091da638546438e511c423824398857f1c3a30cc66a8cb11ce61eec3aa83151925048e6798425142e10345f981230dd61094206810d1042149450b8c1514c22d3424581791612242c67a4b4d99ca2b52091cc5f15aa05e46818123091a2c22091cc5f15aa242c1b88987183a313a090c10d084a10c421e8be7058e0b0c5a6812302420e0413181c7007207420e6c1e51919034e0e68425081a043467988210a4a0b3c0698a1706ca2f0c13188190b3225341b28c791542261c4a2897312ce1f141eb82f1199e28ec4eb4c7987fa20b424a8ad50c82273a5e1c0d318ae33cc2928425081a04341b286eb1042285c0e881f11252292e5508b1492530ff4416849515aa1efc12f8641018614443f18b39125107362928425081a04341b28283086e1bac212840d021a33cc4108525129a16640698a1703a206243e28975162a144c5958aa1153e2a6452586ab1786073463c4d0388ea29842304c1f94fe307a62fc64119c123ee62f8cb281a723ec21282cf15ae20840698cff8dba33e63cf8a5899ef2b5c36e879f14b91a4e56b86d30f7e182a069c0d3084a1034086852502f21a4a069c2cf15ae1bac56a87bf11f61b4c2128821081a04342928a17182a0d941fe83eb0c82097c24a814f0cae19bc05d81d30e1e034c3054cb19c02327465e8e291c5632c42e34c0f981e2c5a47dccf709b23b846798cef04fa09ec0598d391a8a1c1c77d84251c02285c1678821081a14943758d79021a340466d8d0911f633fc73383651a062b546a784bf07ce12346ad847308e235c47288ed319522e046828aa1107a20ec67c4d059d2230644388a951c2a0cec7108c270e6230046198c871c1215fc70e8cd51ce61d545a48c938ece324a681c7bf04be1904540886d139d33fe67b88fb130e33cc67eca1714fe307465a8c4e91f71bac212840d021a1494679882119ee285c1b283fd105a125456a8a210f7e097c32080c30176273c49488190fc6098c47d4cfb8a8e13aa67bccf3084a285c21c842f086a20842068525021a33dc212840d021a14946798821059e20f441d8c15154233e61f1868899ef10ac5f98489050607440c487c50a2611a41dd846b0c8630e45dc8ad500ea07940ed4cf597ba313a60ac489182a0daa679cad7059d33c64b88cc899db311c0ec46bf8d7e1b045734ceb9c6e3352673c2ff19cd33a617a83e8991b07ac16a8c8c969b07ac0f28b4c99cf122422f4ce58a261f345cf45ad87d616b2671c987179d33865448817139d16b63eb85ac862f3bc418b4b6d92962fdc5b6864885ab2f3416d82d4993f327c6894cdf9a26314468a4cdd8762105a3f9c83701061fca5d8cad703022ec218ec72706392f8e5f1831c99b72f8c3944cd9984a1d0266bcc251cc133566128e5e84f709ec6144ca59b122f92613cd1f184d1256545849515a92f2e5e58ad498b3316456c428985122b5a5c6cb8d15ad315e4c48c56981305e46044bdf8cd22f7a5e9c5a517a52d4604e8b50950701c4541442b88563292611cc2315b10a7606b829c98eb31d41464cd38a0a0e22281c5070bd1139628184e494130ae415a45a98b522822668c0670115333e3d4879b080518565428614999b35b437d42d585aa138a665c3e317a92dc604d8b709993159c544899d0bd6270c3ec8b9d13ae18e44078526998f130435d4bab85ea2eaa662c50d0d4d30f62da85831879330e5768cc19daa3b947718ef31de232fe2da8316997b38d46154c9399721af464943178ee6160c61785fd062e30b41644cbb8d92)) (q (ReplayFast.packedGroup 6 0x10d637386e50869305e60b8ad69a932efc6a44de79bc22b5a062c10501892bae5388aea932322f44c84835849601dc2f7420f8b4e083a1e5c835079537962828cec8feb22843fa4db98e0e36e45f14de39bc6286c5248a410b660b3a6f1ccf30dd6377e3338dde9bc3199c1474ddf8f8a357a650c47f194136ee2128dba9bbb28c45168b0e9bb719ac4714dd980d211cc562c1851589375e6c783b49bab285421a4dd388e61fdc56c4dd184ee200460c4d1f8b4a2a8468f442f84de10942174d378c222dec3054b9794c6261c69b81d9172e2d426e7c50d0f8a239a6e6cad50da61f0443c4b3396663272668c1e906be33426cdc017001e366a44ac959112a07626e5c59f0ac216724c8c6f1132137265308d189b8f166456e4dc5892a29fc2094dc39cf6245c73e4dc195b236fc05f4da78a26369a6bacad918b229846ba4dbf84ee13aa6dec83917bd35d66ba84ea9b77207c20746019a0218046d04db99a3a32a26dbc48b1611318663086bc9b6b1e6c3d48ae686d7005c008836a9b671cc43998c0b1c4136c62898a150cce208c6d7c9751026300c43f4dad942a2ee26d5c97f12ea0bfc15a4da9952a0cea6d3c9790be1369605a80be9b47013c02983549b4334245fe4485977e12140e94c13909e304a6cfc355069e25fc40e4a839cce394c72d8e751a560c541468b7715da1dbc54144b7906612da6cecad70f8a12726cdc7cf06e12d3e3f18b4e87e7278431b83f28a071f645da85029b33261c65a4d978fc62f023fac1d309961fd26cac7c510c930362898c0c914315144504d93921a28a26c8c3b10715363e50b840a99db2f746764d8d80ee362e3e285a50b3936260e989ed079536062128c069afb14142f480cb03b11a2656b8bdb0d1135ee33780eb058935de2d289750a0935d613b8c189ae7284c1fa47f595ee1fd26b5c01f141d35a617489c699a301cc6684d67892a12244e74d6192b629bc4fb87a90c2d357e2898a150769083e11d820f07ad354e5088d529a3f25d468f4d5580820ef26a9c97d07e93546246827e9a972eec13b82a6935f26cc4d783c69a93074c286884c940710b4501497b82f225ea698cd3115b11fd64c487f4879719a41e54d3f8f9225da30aca130c29104e209845e93cb22ec4f24d3d9162230a3f9c0710fe5007e011801f15652cd656c826f06b62cd25b6cb6d15b12c7e3ec81d9101e2742205c40b163e105269dc9e11a0a275269bc98714c61fb269ac643144527d64fa8ad687ef122c1fb45a18a1a16842964d33903e34a2698c0671a5f0d7c3184d2d82c206744404d2b889a3a22694c4270819349e56b858b17e13496084866b15ad1fd63fa8ac89a1b206440b834e958f28544e74a379d0e28da55fc6dd158d13ce0338d0d1621006e2128019003613ca3daca6311822afa3cbcad70f2e1ed43254d2395ae208c3444d1f90662e52598caa11661343656c804515d2343268ecd41030635744a44d1b942a317a686c04500860cba683c58f0701341608189a6900b2b6445b88049a07300c4a24cc390ae0e0a651c5e90a0a2ed2649c077172531de6018b149883215c610c39d07192ed64ed89dd050d2d6e0808bf4969b192c06d8b169507399c63a87bb146e2ddc6614a0187620e324f2c995123524a66b68ca48cdb19b456a48cf9c6e33621f0c3091c0104ae56a8a810c820f8450080c301d604aa418c91d1013281c64f45358f7e16942898535181e3032095c9d502fa04ac0ec459d8a262c5a2cac55b082111a6246836508d112de55084b68aef2b5c3cf85990d2514063e288330b4a25d4595851319a502fe37580be890b15842f243f782f22c2207cc5130a09034e3e2866710462efc5da40bf817e034c07c8cf312b60bfc246882710020f9c07a895b05fe12344138801142e308c52f84eb00da151c60483fd130e34641fb8577084a0bfc2c583b1091a0ff44c38179104e10345e28109021a04140e880750f8a0f5c626823b0f521e6c1a58adf0a3620641b78acd122e10044e843f7930e246c41183f7050627b43e283b487ef14442858c4503a50a0e41185130f8a0ed414143cb8a2216521ddc81f08190a0e5df882303a62f7428081238712308207cc0bf1a0a0bfc24680d3189230241f380df0506098c21b8513104e20044ad84eb01ea297c50b87c50b1603e44bf83c7144a20240ec842510422f7207cc58b0f8a10dc2898547104e285c1c08b53024620c441a89ed10460f8c3e183bb0d56182c17880f90f520fdc54e8bc100ee23e40e4835082471f142898123103223d42128d0d0521098e56b8b5304b9048e541882313c902fe68280d3017e048c17f8a1715aa343c1318c57090a0f2c5dc448585fe260450b8ad51a1e098c62b84850a26233a1e5cad50f7e190433488231672155c1e5859d0589233e56a87bf104a220c33483891672260c500859b0b3b2a2c1fe448592fe0ad2078c56f01e22872131c7bf056a25fc28982630ac216742f242638a2620c468d40bf95aa034c50b81230c822d3405f89871502275467987bf15b615ec3748a97153a280426e80eb15ea13bc0618781194502fe05f8a17024633cc62b8928817f285c069812315aa2d3417f864112b6098c4c38a81029e02fc3df8a2115b615ec50080eb15ea13bc24280c284c7285c0698123169a0bfc63c8819027e098c49482ff12b6) (ReplayFast.packedGroup 6 0x162c4008d6118ee3724301867916831e6c20084bb16810c861908ee107ee2f6c20589f506ea1a9c2a980bf07fe1ea44dd4321919a33cc56a8c091da6136477d8d391a9e12fc6428e1518e618046a08d570c0a31846668d79160e2ccc6f48df31a3a381c6888e0b1c7e33ec7338e71063a39e4713857d1cee0c545768c051de630f47788ee31daa377c2628cef1a0228c472e8e6f06423a4451a86f50d110c861908c3f146d362641a81da937726ec13b8d9f135a297c0d984ce968325ac4934a379cce396c7378b41146e345e4b183690f222acc5a44cfb898a33bc6bc8e670c0a31cc5af8d171d2212dc5184c719cce2d042268c7092f725ec20f8bf3081931c67288a61142a34e45a08a3717a339ec73e89630d8a1e4448f8c9f17d616a46388e010796256c40089e519f6208c5e881d29a070fdc4854c778de61bd44f28d88950734b45704a35916a31da518ce011c2a340451848cd946a33cc7298ad91a7231cc3008d411bd237cc68e8d01150635e43818ca91cf230cc64285130c0a1f142ec8c491dc2285426c8ddf119a399c22683ef15aa35345438dad1aae30c46928df51c6a36dc77d8e911a0631f2466cce515aa05e44664db79cd63912681c8e31da52a0e51a8ad9030211cc1768460946b28d456a8a5195b20f9a51accf3146a2a842cc87bf0dd20b3c2e0cdeb0f4e2c3c33383bd1822372c4ba85c11a0512de1e58aa1096e1bcc0204a3599e6394c56c8e151a7231cc3008d411bd237cc68e8d011d2236dc7708a15130e136422682e9072a162c59a82cf1af22a0c3818ca9153a2a5c73c8efb071630cc642897f0a2618143e284c51686249c65185d919de2b546a785fb183e20c470d84bf19a2399c71a8b3315661d144848e5b16922d7c7378791146a2d045288e3c95072b646798c731bd234e46f98e710c0234746a08db7059e35e41748395166a162c22684d9130e28547708e911ca638546808e8d15aa353c70384bf1aae0c7473c8c3317da38d43a38473181234c41c58c851da62acc4bf85130c0a1f142628505144a176467787d90b522d2460f8b331df62a0a746cad905d20e544c38a1519e63a063df88fb1502316c633838a9b4f15742f98da69c372b5425f8d4f1a7231cc7188b069b6f2b646db8dfb884a10346928dac9b6f2b541fb4c319916279c6f74b43930e28543e68a8118d128c61588915146120c64188b431b6e279c0c24b499c2a30c41584b438a4a20c66a68d5715aa2fb44188e1a8c0337a43004321980a3bcc2da874716822d2476a8321062f3b8c18b457d9bf62d0c2be4e27919e389c5a1c309168531f63a28909169231f273cce150e7e0f846fb432186421dba576caed0edd39de73987509ce337c438345958b2a2b526f5cdeb15ad39ae03d8dae93d734dc56b41859cae27aa062c1850189399669288429caf2c9c6f6480b945e202a726c94d1b8d31b64408d2d18d922164408ba1110939164ba84849c832a644a8480b83a6202c5794e3f9cce1eec739857d9bf615f46ff46c58a62370c35f86c49c6b3854575cd1115d5385e039835f15bd2cce7058e1d166530c61f08c3095d733ac1f08b9692a3254457545958e9e165263ecb5f1e4e31f26d2c3271b491fbe05a87ee9c070e6442b8a009af735ec0ec4db7998e14923dac6dd15421ed25cbce09172d35ae2208b5a972f37e47014b09811202740558b96896f254c1de84b6946337bc5838e0118e235ac15849278f8a2ab233fc9871c2d19e66f18a568b532b546a784bf1959149625f8bec89932b5c2d28b8c88df0414471429d84961efc0ee426b85da11ba0e7c989134d04ee37582cf15ae162c2648a15132a020c2898e350f8a38fc09d8e3f1c6a27945848ad882772f6c5dc83d70d4e154c1ba8ad5137604ec36e8a311b6e2b640e786790cfe249c4d541cf924e1fdc4d689a7039e06cc14e85a9140504ee50a8ad70f8a144c5ed86a713760dd42c583d70276154c6a9899505e228b45208a9715ae1f140fa85250776102c006830d07fe09ac6e9847308e226b456c8a5f036609842678d9e99870e746614e3f859e2b5c0bc8e3b95aa28542898bdb175138d624484c99c762b643fb8a61142a01c440984c9132a390417f807b142a144c6d78e3512fe25ac4be8d07084a0b3c5e28ad70f8a38fa71ac9df102628541f98513059e38d456b4e4193a2122c5198a3b02f2249c4d68d29059e389456b4e3f999e0f5a71ec321191f3b5c3b38c8e9c772854409807107ce132271ac7c51c5d323e7728bd7191d38c63028dee9bcb144c6f28aac9c5f162c2944e139c262b5a713c8cf0afa37f2712c58b0f8a20aa300cb270c0233ba701cceb1c0615f267dcad9117a33ea3f7c4cb0fde074a390c1790e4137ae3748a5c964f37ac5fe8c27164e36a2245c4950916275a70dccc71c332fb46fa8e0f897e383a70bca611bc62b6a709c7a509392c0e1768b02998b19a46624e1195ae19a45c64b03891605e45814e0f9a9a322a1ddc4250775383656b858b0dd20bc2703cad51a9e12fc6ab89289b73326c3904c0d8b4a3032381c7031b712a0e5418ad89c0738e466a4dff9c72335a6fece3919b137ee71b8cd69bf32e2c7114df7970236ca6facd6f190d37ce13d8d449be309ec05949eb93d61aea6f7c9eb0d7937b64f58d429bd72a543584de9952a1be26d7c0831b5d)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c30a428195ae2a84706401b859e2b5c375801b1c7502fe6d688208037006c05f839d059e2b5c375838b12fe1f145ed8037084a363c20582a91412144c6378de4817f0e741678ad70b4e0e0a00dc2cf15ae2d6454f8a99077625a41b780bf16621bac3e28a75073a24ec1d88dd11b363104498801b0502124c5ed83530dbe329a5acc2cf15ae13245ed4b31859e2b5c36e88f995421a2236fc0890a0e32ec1ba40bf8dbe0eec1678ad70f6a0fac53a89691a7a12344b884251156102c206845f017e043413b87cf03ea074c2d088f9129a124a36fc2cf15ae1e742d28d9d0dbd0dbe1678ad70dd628544b483bb14ea0fac2d687d706de00dc2128d8d091a1f144ba80f916620a7656b865d16b20a72598cc17016a2cc260bc66916b12cc628989750f8a28540e98549143a34b46f2866b081e19f46e08a6598aa24b46be8b2a853b18a456b879d14ea074c5fc8c170a920dcc0bc829c86df0eec4b4848d059e2b5c375823f9b1a109401b87d70b5a29d450a87c514ca144c2648e11182e152436d88b7169a19ac50e823f073a1e8c55882a915de31542bc836f1a1a22124b4c3bb15860c9c4b48b31189305ec246846296632b0c1dd8c49059e2b5c1938b3098930b3c5f8cad70b4a2fc24b4cc49059e2b5c24687b51c2e25a2624cc4907760b3c56b8b31064e2b0a624c2cf18272b5c50a85a50a2638447358c6a92d30b3c217cad70b4a1f141d386dd15422f4c3428bef0cd608ec01b801b085e2b0a1ddc96915b2304c1dd8d9b12b1304e4b482cf18132b5c581cad915420fba532cad71b6213224b4cad907de0b3c2974959998609a460c43bb859e2b5c5508293011e306413483ba8a03285428047f587d636f43fa40f992ea03e243dc9690a05209656a87cd04c914be56b83058dba349a095c6eb025614bc0c08ad70b3205e456a87bf084a0c140bd8aa110561032182c18115ae05e456a842503120eec5ed840d060a15dc41288cc8a5f1bac6fd86eb059e2b5c095858d15aa1f14297880b898a384c1f78ad90fae377c2898d8b01b6202a297c2cf15aa04ac2978ad907de11cc1768cf7119a13cc56a83ef130e0bb45818ad70f8a04ac33fc58d091a25d42898a151b1a12dc5128d7715be36041ad81d509c6083469a81da8a5f10941678ad70f8a04ac2c68ad5091a25d42898a151b1a14bc1f7867f10f60bf60828d25021a1aac6f28c1306ca08440cc84e308c606a417e487b95ae04ac43ac51312ea10943e2858d081e0b0c16382ff10e919fe50a851312ea253421287c50b1a233429ace4d0aa229d401d8c6d1c5e379462a866b0cf914be56b812b1b1a144c6ef89750f8a16342468cf71542233420ac2ff076228d45c9887503e20b0c6dd420f8f7e285429a412b882a35ac679812b05fe20b471d412b859e131420a820f19e6126c5de8ad91ad6290451f8a2d1466340c1cf83b105fe2f6c6c7840b025610f421880bf1b8230240bc848d04ee2994401854d1942368c69d84931766069c11a81d90a36081c6298d50882b1bac147c8cd024333cc090420f8dd633cc2c5820f0f4a197416783c4841f352c67982ff17b6363c43d8cf31a7e363c6a58bdb1a0625841cd8391177a2b641d88cdd059e109417f858b0cfe261c6f18a6115aa12340bc87c5051e083c51d84150a5e25645ff843d086202fc6e08527179a200c6d1854d0a3607641038507009620d4609487b989220b463c8ad50f7e21ec12f4d4b99e6233469fc79f05fe162c36f8bdb12df1f143ca461592de1852681c2ff1b2130162f98c0498db20346364c7d813a027c1d88bcb073e0e2a623cad71542311a50eca1d18f9296e52d8ad897972f2c56c480b9806202a63ecd4b0c8d209650a817915aa19040c08ad70f7e34941fe882510f6359a18ac49b090e0c52472c8e51bb61a4a638c8170c6e37145634c65942634fa631c97111a1311e374828882572b543748ad50f7e04aa602c55d07f5296e52d8d92979731940ec48cd862a33ca29ac5351b9636c218ac8cd19ca0c54576cad518c523365ed8315189236b4466492b925635ea466c31515aa12341f78a150b16233417f88270f8a2bb4541ce91129a3034608851317ba377c4ba8939107a2a0c2934aed862a2b540bc848d0f8a3bec6398de91a7237cc3008d1d1ce23504703831d1cf20fbc7288c3313763b4c6a78d57097e136450a8ee10b16399c4668c850a2618145ae8bdd18c2190c6668e3518fa28de1b484d11596081c62381e71b122f2a4ddc48d02f211c41ffc2ff08c50c566798315119a264409d83219bbe375218ac8cd1bc633cc56a8a61062a162c3e28da712f2219428988e7142a04ec4c387d901a6307c6818cec862b0b3c2628321147e33cc54b8a9d15aa123446682ff181229846f187c50b16144c50a831507ee2f6c20583750d4e154c1ff89bb017d0c5669c8cf31a9e2b5425f8c851c2a31cc3008d411aae18146308ccd1af22c1c5998de91be634747038d111c1638fc67d8e671ce20c7473c8e270afa39dc4668c091da60c5426c8aed142a1314677832115423a445198a97153a0bfc68085d90f8a162c2898efb1dc236646028ef3187a3bc47718ed5146e31c46cfce511cde0e5472e838b169225fc2828cde86430b3c2628ad5091a233467982ff181229846f187c50b16144c50a813b1aa6261c190898714c2) (ReplayFast.packedGroup 6 0x1203cc07f0009015603e8004809301e4002404780aa0002020c04900090096023800480430094000401d800a0084003401b800a007400340158002005400140138002004c0014017802e2bb41678ad7084a1bac05f40178dd6005c56a8dfa802f01041678ad700360e7401b842505521bac6c78bdb059e2b5c3e280170082162c6d585131bca30dc637401b803628cc51d8041002e0bfc15a897f186e29446e88a61130e0b3c56b858b0f8a144c41589af1a52238c4d6401b8082005c17f82b512fe006c1f38a5114c2378c4c382cf15ae162c20586eb0f8a144c07880db059e2b5c3e28041002e0bfc15a897f186e354c09d8a511ba229844c3858b1a4a19a469488e307c626b433c8a970a05036e50b85731129006e00d8041002e30da00dc3f715b225ec243828f0816285c06f82cf090e109c5e2801b1a52121c2138bc5059e2b5c3e285131bae0a3c086810506ca0ad44bf8ad70f8a036c0fa8bbf07ae170c49340db81b6207a06fcdab14c2144c14782cf01be15d451f8a470d120b3c56b87c5073a0f345ed8caa81bf0b3c56b8bdb15ae1f14147801b1bca169c37f401b95ae006c6c540db85fe064c047805d09bd005e0208d0f01b61bac00b851312ea1f142d280f900820dc4068cd8b142a083c6ef8e6b182e2b540e982ff07da0fbc068847515b2374414040db802e25d437587c50b4a03e46088041059e2a8450a813b018b305c1f185c30c05006e28987c50b4a03e434280db0de6300c6c78be0802f362c03b86eb08ce036c00b81f3018a190c00d836b08a21ba451d845515aa037c6c78cc5139e074c40c881517210dae233817b1b161bac6738d8f17b60ff200dc0170082006c6ec846702f62b14232806d15b20dc4020894d1ae9005e233804108de024c1bf88571b16036c37581f5104605ec167846106d60b3c00b8d8b01b607d44118a930082169403b845107c62e4c2e18dce86d70dac6c783fc88c311a42308c4715a911be02082ff07623082233c6eb059e126c3e28d8b1b1e2f6c34283fd88ce1f1417f882d07fa2b5424a8b0d0c822a1c5a744678ac22bb21b8cd8b01c224e449e89330dd601043e2837108ce04ae45a88c902562b644118ab9142a206a233c3710dd61f146c580e1127624f41818041059e006c21ac7a71bce348c05a81f515b237644148e0304d50dc637587c506e2104e07d8d5e86e301046c580e1062a006c0bd836f00821bac6c580e1062a1f1418186690a1a20b456a825f1b1d0dbe0e980b503ea2b641cc8dd919d201a40908857067e35a218ac7c5127224f449988c90de60f8c6a4850d0b7e17a2140c94d09d504ae55087c50f4e3552020c2cf0081048656c847305da18c200bc121059e2b5c00886eb084a20842058a17002e07d460a8365105a31e41fe8ad5101a190421a84950f7e030c4954121954233ca020cad70082048418a404195ae0dc417f828106de11bc56c8de30242261c0958a7f0dd6233463e8041183a363a1b7c46f05022b64530898715ae162c0958a7f15420dbc24986790fb2010437a89d1183a20545068ccb1046373c4fa85f90b72296c6da428188de261c56b858b025629fc375846708de261c56b858b0256104c3df8281084a3994678441395ae04ac23789870b1629fc56a81790256104c638804088cf2eac233897f0fb201043e28d7313a2307450684250a26399447383d306ea0f5c6ee85f911e6049c3298db489272b6409588ab129a027404f8bca88df04ac68d8aec88cf04ac22fc58b175625fc6024413825610363e28c6286e304ac0c8c58b1b29010658f812a80370dc4167819115ae1bac020801b15aa1efc36986410b2a169420f840d08de376c472810d10560d9454f841307d62b6440088051c82252c56a87bf0da61f8c0e980b50fde1fcc45c8b6d10321c2c2cd866d092a29ec4e289cb122e33d2209cad51b1e2a1a1b8c19115aa0b3c56b86eb0c82010456c8a75003609b6400880512961efc369859507d6132c13681d3016a1f8445c871d0e26073c4d9859a84db2b5c2d28ad50f7e1b4c33484e5150e27ac3ec87190e1e2f044de859a80830b3c56b80411542064456a86eb041e0dc4471826d021a36e21b8c2cf15ae006c0c8804116f62a6454f8ad51b9a19043df86d306e212542cd88250e96117c56b87150e1e1c443498bc11312208a1b8c2cf15ae010455082ed07f901061678ad70992376c1678ad703222b543df85a51b9a319436987970c061e8422f801b1582190402084950b362094384870d1b2d01061678ad703222b543698ac10082104c1b882ed0762271c0498a9a88bf21ec2014413930e2a041de8abe86e30b3c0c88ad70dd609ae1078ad483230b3c0c88ad70dba05ec1b84191859e064428087208323006c167826b14a2185436f819105fe2b5c402848d14ea2004720894b0b4a1f1422f81930d122a7c49b893b16da1edc07a850308261c5c24988d90fc634cc64985a088272f6c4f54191859e2b5c1358a510c2a0fac3e285a510c60bb4246841308ce06440c98327081630ec0f78da48dbf006c16787f515ad18561678ad711f1140656b87c51bb61a12249c71b0e2e2f02135c01b059e2b5c1358d1f0e42124a135c49315b212340bc826a89270b3c56b801b05fe124c68f882c89272b641678ad700360eee2808b0907dd006e17f801a86df)) (q (ReplayFast.packedGroup 6 0x185248bc54f11dd23e62a2860c800f269400389ac89532b5c10c8b1d095123ce56a86350e9a19ba475c4ef0bea174a3fdc37903b21fec32444f192b613c4472c5510f5a1732429cad50c82159c54482c4908f1e94423484b9096214c4d648e39146227c57348d98be6152c2e8464f873a17cc32748cd942e110443f48c98c7219ba3f3c1550af11d5e0988b13026d1a0e1c487570fcd176e2a385db0d050bc61788b870c9517c62ad85f30be1231e048817503a202140df48b9847608ac32540d995aa079c06c81e0913b13743ec84ed0d01225e573840313e626a244ac7b90f92100a443c5050bd2032c3ec487b848e0892048c301011e0242039cad503d201cc0ed466181d611a42f545018cc21402431c54d0be61742417c5a5129a15342f987a50ba120b60ac8825806a19f2410c05503a91e66122824f15c90cc656c88050fe6019419843d78f721e641eb40ff8056024c07f8026903711cc0c4846290232b642398061065920160aa815906bd10a621480d5025b04b458d812e8fe705540ac81d48fdf09d421482a6812301d402e80908fd708ec1158650819308dc064812e8fcf147c3a983888fcb204432a43a9929e0ea456c47dd800612644e647d5819e04d2390cad70cba1e74308470b9c0a387a087c10f1a151b7e36687dd1d291b3618987211d050c4e189870b1cd90c4e18986df1cb10c4e18986cd1c8d187600083b90c3913fe3ea84fe8def2a3c49246d1954a248a24bcaa31409039624b80e48b631b442d8445988b21bda3f0ceeb1df11f7e7278e628b933c042e447dd9cfe1c86734870b9caa1b7e72186cd9c5a1b322a1cad70212065a29ec1f10a8614f2309c6b50e4101660f8805d00b116ae0f380cf0e16146a270c1ef09c114060f98612812307c404844b595aa036436f44a183e21402210c5ab0db612d210fcad709062c8410f4233873608cc21084a089ef265c27b47d384261f72196c32d15b11ede10b8a268f17084441745858f162b5a264c2090b09038e32180e2878301dc264432b86562b6210ac2150781196610686588f6707c402c402783de009a14ac211052918660f9861884af084c12b44a9843e2b5a110c22115ad08f611e84a88f4f1e7c2a885d089731ad425c42f786ea154c35c81d882ff025c0bf82f68e8738a41698e2a85ef07c417b87428f4301dc03a82c48f2f0abc57d82aa8f1f0ba41c341df95aa07940ef474b95ae0424115822089f32a8c27c419795ae08c42414195832e06540e845e58ace1792307c0d7046e04ba0ebc1d715a908166b182051ac9182664a8c970c1e18240ec474380c2016219acad905d609a419a47218c6e1ab238dc8970e351c7623a89a51ba5193e1cf83950c9e174238dc89d03b116260d18187134d13862c484e709c1176e2ed85d08e2f190c03b873b03ad161e2c3858903a51c5656a855b0bce11a43a14713876a074a1f8c54d03e222f42aa83f082a705840a98ad90ad22e9c475471193522e644d5417182e22b92257c7af095e1472296c5a50a5903be1a580ef06a1199608484250261042e085866515ad05d60ba817703a11c3620c842115c91c2e58281c48e1304040678155026902460bb8058811b023404881d08de70f6c1ec81d08de3106c2118ae48dd72b64400894b116a2984275421b8436089459b87948dbf079c0ef41c183822bfc0e2468992ce25cc573468595ae1984379878a8cf318f40e9465195ae1f04374878e8c9f153456c461d8c7e0eaa30ac817142a0f1a1d5ca81075611da309c61f0c31172e597821a8ad72b5c123856a8a731e9429c45bf85da118a2dcc385168e0e02198c33115b113de32d863d09ed16563e687c50fa615ac56a458192fe144c1ea43df8c4a0762199ca8907bd0cc61988b3f066515d628983d28a77231c29d456b95ae063c10c453b918a074a29ccad70f6614de0c0821a8a4711a424381d88a431a9c5c286a88a3f223c4488ae68a3b17345ba85ca8a2f03dc0ec421d843a2b5a10cc21915ad140646586f10b2614f227bc1f30dc2187430c44e58c7e074a26dcad7045a060410f435f86be0d6c0ea44d791062e6c443448f891e2a3456a43dd87920f7453a84d289ab2b54246807503ad134e3ff89df134d132e45688b103a50bce17b82f303a11326569856a89872b3c27b40e395a2038a25eca7f102e273225cc6370d5d12d60f88549116e14f2020c2a700820aba005cabd001512ce55b800a89632ad400544af955e002a256caab001512ae554800a894f2a9c00544a5943e002a251c9850015000e3f5800289371f9c00144998fca000a249c7df0005001e3288006890f193c003446f8c26000a234c581000d119e29d800288cb14e400144618a6e000a22ac523000d11462908006889f147c003444b8a3a001a205c517000d0ff626d800287ef135c00143e789aa000a1dfc4d30005001600384c30009000600184bd00010ee600184b90001002600484b500150ede00484b300150dfe00484b100150dc600484af00150dae00484ad00150b3e00484ab00150a3e25380088517129400442818946002212dc49900110956227800884a7112c004413b877e0022082c3b9001103ce1db800881df0a2c00240df84b6000206dc255001102fe1298008817b03cc002408781de0012042c0bd00010206043800480ff0214002407d8102) (ReplayFast.packedGroup 6 0x2b642b48ba50c8d2e9e5a98a558762318a480c10917e918b61e783e30c5a2b52429c0d701aa26921c9c39307091d4e56a87cd10a5041e015810689d314442cb84e88a7f38a429f8e2a8d9b1d4c32c4443929a110a361ce2905c638aa224c17304410afe28a82bf10fd110e2a888ee869b1b0c354433d95b2154463c4267949a110c1a6890104ce1b3474c42ef949a0cf2138ca4d0e0e35741388d710e52361c39f82ef08922e043a28e2114a638dc3b38e4b174e295263ccad914ce13aa638c58d12a62512632c6270a4d18b656b82470431095e316863104de095a03cc35500f20d2a631c39505d20e32476c22b10f51f7e7048e230afe1cc472587df1cbe1d147398a531d121d9c5af88ed14a9314e5a98bc495db00dc5764c478b161e7c3ca4c3b8bbe399a610c427083a1c4260ace29114a38aa5d6c4bf1ad9219e41e851110fd1c863698ad70f7e1c845bd88668f87142c45288808cb7142c35c86aa8c77092c110461f8772000432d861f0c761f0a370c6e10dc6074a5b0c63f0c31174e2e98b6110c51f0e3e189669347268c5d689a488c3278456c87d90a9a0df207dc46101f6074a0adc15b02ae2b925f0c5470c192f6e4bf896d0715022e49f838280fb07542718067009301f4022804901152f1608b8224974f397c7798e731dca3a245af8b209737092c28986aa8b972b5c2e5821c89132a2c24489cc90f705cc43d4b998f82162c2f54b9380760962589c069037d2bee26e8680956f025437f45d38a9a17cc2e949c194c21f645628b130c4a2ada4decef10b9122566b181ff1ac91f9e0c082248fb7032c22585ec8d072b543ed84d707121a0c31c866f138226f41e347658c52035c31387e702650d0e44a88868437086c2c2411d868604723b1c3430ec50a7e14f8d20823b04743b246df823a3b6a19ec33d1202099c1a686de8887110c57d4b91845a025408b887a961322d45844b7d92b62df2498c3b112612a362c587b90bee17a21ebc3d715ad138628684e093431b542a085570c190c060c680970602137a132c26515a91f2e0c38ad9033a268454642f185e22b5a2aac6db0aaa15043e54b8f88ea28b423144a18aca12825c3c06b15c92e163df88230f292c265508b088ca7194c5474b7d8aa22dd64008a7511dd2dbe0f781d296db08bc1138ae496d302540584b59812e1eca5a7c22b0385294e529876280ab0b741708ae48093012402a81c2967b20ec41e8b3881033a1403fcafb1679011603f8045038501f603e808103852d1e2e88b610ba5287e35c8a1e8c2f29bc30b4b458c0e2e3c2c242e19c520b8471542dd9c560b747144297852e38a23c9c79306792bf609b8afd0269010e0df804303892c2e56a8d4d0bc22c2a59fc5b511db047447649b5936a2b62199c33315a92cde01682a69663074404680268cbf144432f8af2965f282448e81d889c3197c270416d846204c20b4c16902da2b9251ece891de63a6c7728a3d1643047476c46eb80d21baa58ec0d713452c6e50b843714fe275a142c819050a2742589ca61130e2c1255ec42515792c2636e8a6714ad2c164d38b7d13592af601b812e906f20dc32a472195ae1efc39047bd8c6218b4030826903a11ade3de86b6955317a45b785ec810f06fc04381c293d309bc15748e98b1e1742083c107025d11f61ed86f305f2206a195cad900d20cac23e8b4506591f86239832c8d3b1a7477387e1157a23a21a0c69d13d22aa471c8e4b1c660d022d8c69d0b610cf6554833c84f30d34480826704f2387a350c34d04ce1a846c2429f869a0a7a087c267069a043a317c34d04ce18ba189c26712020d3418946a5869a099c3524aff84ce0d343508d7e86330d3413383191ab11dc634e877088b31a7422c45c98d3a17223b2caa90ec91d8e554876295f72aa4766411d95523b3a012c12f004a04d208dc11b023a0742576c231021204ba214c037046e10a24dac94d13692b4e2898a1510fd2b4612587cd03b90cae56c806908fa0caa3c7c3990f1d2b3e3ec898708ed1e2656b86e915ae19443e08b870f112b164c387d913552b0656b8117157f091c1104abd89b23bca55bc7ff03b12ad62128109155f2d542074aab907a10164b6894487cb018c0f481c685930f9436b8405059109963e086e704c91bbe37286ef15ae0254116821e9553263476442c99ea20b223fdc7fb15b1167e2cf85610c192a9e06a812e91e302544784715875a0e32272cad50ab61c54162850f09c92a964bf897106a92a8e2cf85a303a52a6e0158026952717d427788eb16d2173a547c5f70bf22b9a546c19d030e191a01ec029007a009a52dc3b112fe0e2449887f894a314244c74a47805e009a513c81303a51ad635a86370d510d067248e611ce60d024a7cad7048e253a50fc6b503b11ade35b86aa9413358c3ac8d6484af01943f940b7816e095a502ce091c3927be77689ef1ddd27d676a8ee28eb71d6c0ec49cb9a261b2c68a49c581aa06fa4d7c41101cf03b40738644932f2b5431a8411024e1aa24c2c509110524c64bf87618a12135a1a0c7550f761d8474d8763068224c24bdc077069525ce400862713c2268a464cad50e9a23224b4c81313a5259e30c81d2929f045c10c49318ece3b3c47488ed9db223b22f3c44b0196179a495c74f03b109361268ae4924b196c32f81d2924735046ab46158a26))) (q (q (ReplayFast.packedGroup 6 0x13645df4d29983a1df61bc8b7c8c93243c324444394ea110a363c6c7097e1df24e6c9030ac619e44e64cc196423302626c90b183a149c4a6858d12e20fec62689051206092c38b89ce9793203c3ff878a95f32b5454485670f9a195e320865685cb2f2469482e4826704d457c813297f7162c3e08bfa9d1b255c3d34c2d9c1230b2741c7e91ad939fe1cf8395067939b665c86bd192139a61c48b2a995b1f342c04a4f8a0e17ba4d2ce010c0a293a464cab3195921e643c88c903b1031e06380c10d511fa62f08d4e8eaf1d5c09b80d7134906764068c43033a061c47745b9901a16e2223c7e90e2103960a181d681c7111c07280e2975b2eb456a4e638dbe3b92536c3b114d908a611482249cc329ec5474cb798e633bc65b4e5f9c5238ac60a8a4c9cb3204c5694e558a122aa26eacdd50b9938162a885f70f5635d20cbcad7012a065a616ce1d19390db626f8bac86cf39ec73e836706da2b92615c1511a01091656a824503bd20960b488251b2d2fee369879f0c95127e62e8527093d2aee3df8b39161d272e4e58b2e92ab0c1c5fd459f8a92167a2abc03702d914f62ab853c850f27744ed87c50a2617a428282868dab142444046a597020adc26341cb8396071a2cfc6d50b3d05a673d8e7d1b2e0db41b381688bfb38547008e6719de1a942e28abb1856396c3dd8e6f16be2c847728ef30b6a1dcc6178955185a17f42c18ef11dc63b5403f8e851c0a1b0c6cb4c919c2a3804733877d0b8a2aec6158e5b0f7639bc5af8b211dca3bcc2da8773185e255461685fd0b063bc47718ed500fe3242727c63913c2189c3a6865897d338843988c331c02399c70484c71c3a39ec73e8341123e38a47108731186638047338e09098e38744b18be90681393644a8a091c97399c5078acb184b38dc3a28c2514a6397c3b38e73147939262608d429c8f01dc4274e439032275a548c4df1ada13045038ab2854b39ec73e896315210a8e15282a302612d9e2ad8b669c7b17f46164e3b9c16387271cc54d123e1462719ce851c3a39bc716ce331856396a012c02503a9094e12982550269039e2f980e70bdd14ae6ca852a9c3f141c3544d238fb2274a61ac02f0cf91d067338d5b1292361c5f28b811aae35b43998e211b0638dc15b8c251c121d0470e834089bf350c26f4a3d947a30d2164cb211e4e0b2226fcd4d1616355c691405b80ea137c077805b03a90b4601a82d105550b267728ef30b6a0b2227ac79f09e911fe23f8e0d88d6118a1bdc37b054d38166778e85176e258c1b4878d1566171c63dc6a50b892efe3b38b2118f52eee4008a6101e929ce5df81d30a1e0962536c2ff073a02541c649af94e629b457348c383a6230a3a7c74f135d16e644d8c4287270eb41c94385870a16e45dd40bf843202fc2414b4b9b8a2d2c6d54dfb81b2012a6f5c6430a4113b627685f50d01379e5b682249bc7149c3404be18dce2f826eeca7915cd376e0ec87d9024a1c426ebc03b0275375622785d09ba7154453a83eb09d61fdc5174dc592c225341c14dc1929a17325f0c56517c136f614d867c9b7308ec115860a9b5725844a683848fcb1fdc3f24da5828e19f26cdc97d12d6100a051c0a501452b0656b81731581365e4b181d506d12b1604d899e8147028c097452b8a4e14ac5624d958ffe32826c9cc1d1b1f242c5714d898fee13aa6c2c23b0f4a02f25b3c09f013a149c2f78b67133907fe6b181ff1ac9360631c84769aff08240ec4d7b85d20a4a6bac681007634ee1018d3b0ba1332e665838a9ae7143c5544bc99cf60d9c73e4b9389de07625c3c7f71369293644d81d893fb2ecc57282af00ae0e3215dc02f004e0aec155472b8e5a1cac4e647df8a222e4a053c0a710a91b5e36b8c2c82770a9c155813b170d0b3621e82cc89eb154427884f5025d1f461ca82a68f0f1f444fe8c73190a18143c344c79792131c3ef426797921f444fe826685df2f244fe87d105dd09c65e484c704e11a76263869c86832f24263834084f31f444fe8a4d04f11a864fe87d10d41043e4fe810e8c5f27f43e8862e86272f243e889fd149a0c4a527c9fd17921f4452746a593fa1f443524aff93fa1f4457f431193fa1f4418842e793fa0b9a128c9fd04a10c663e889fd063135a65d98ae5075a0e2a6b3c03b0d1e04ba6acc23502ae04d232fc4f50cbe0aba27ac95b09ea17326aac5510f3e34f422785cc9a7b1e7c3d38d3d0d01354624f85ea8baf162c29385d68cbf258432f4d4b82f6063c301492b8e9a24aa69fc5510f3e162c29385d50f4e34f601d8d3b92c20a9a69ac7cb0316244c4b0894d07150b262638459059134ce25f8d4c817b033c57e80bd038934a61098ae49a4735bc69c86bc83f707ec572484997f22122690c0bd038d2fde4008bf696c735742d7496f904625ba101c5d116c617520ffc20303fe0752685c095073a0e0a67ac035055122fe56c838b073e22fa679cad70789339e32181e099970ae41574cc585d220a265dcb211dc932ae01d82a6966f0e9c59b4ca193be26b232fc03b0b9909d613a82ae8b2f165c41e865e8347277c582415f82be068c4e8433786be0bb419b4c97884e103a64ac1d315ee1952649c30f070131f64b0838a98f327f4642860505cd318e6a18d57175916fe24685be97eb2e047104ba595b2256c45fc5510ad120de45f88368c8f) (ReplayFast.packedGroup 6 0x1efc5dc85130cce1e0c60782ff16a60e0421d8cad0e7a31a2138cd7904e23a4449f883d10760b8a1b6cd4f1ab635c4393805b1af232a45c08e210e6230cc60c8a950676309c6008c871c1204ea129cc2916aa01f401f840907920f6c1ec898d1a723bec50b8ad50f7e190465982531d22306449f8941125e2cf441e883b11720b8c50b85130c821efc12f86a90ed6208c29e84cd18a200ec33242e395760b4664c882284a73804677827d04f635146a68d5b15aa34046848a950676309c4a48d411aae0db46528b8101661c1c3938e151c421cc43208cb31cce3c9c76984d91dc2094c7108ad50c821efc79384d91dc210947008ac305a22b5432087bf03020b3424a848914420b142cd886d01d6097c3548c4b0f061dac22882e285a335e46438e090afe387466c83411c56218442e86a913a612244f0847d141e00bc0b3867c84a739445f48253190e258c1b48d7915660b4426082070d7a2a42129ce0119de09f413d80b31a8a1c1c6a68d5b15aa34046848a950676309c4a487271da6094c56a86410f7e2d4c2c5843b16ce28945dc8c990fb225a441142539af21a7209dc57f1c3a335473987551962396c3dd8e6f0ec63a3c5bb8e8519122eda02dce0119de09f413d80b31a72351438384bf1ab635c4393817907de39442468d091e4e0f24769840907b60f64212822b190a094419d8c27180232945c083e91d2210ac17f8b5308fe0894147824113fa04ec0358253005e00d463f80cf0de60ddc02d43e99c421cc46198be90df61af42608d131a2a24540b38e4a84e33804677827d04f634e46a28d411aba16bc6548b8101661c1c3938e6704e238a47158be905b2272a171c0c70d0100fe1ed898d084a285c2208877058e2f9c43782c3005e1bcc1b282e303e21efc320825f0912199c01f8c0307010b8e56a848d12a901f62048425142e3bec6148b5507d22b546a7807d05c605440a4814d0cfa00bc3798ad502f21352171ce0119de09f413d8d391a8a356c25f8d71131a0f641ed83c905c635e46548b8101661c1c3938e151c421cc42ef8d01183a342454a833b0daa3a444c6889a8dab3c9c6138c01190e38242bf8cd90daa0fbc72846d5897e3b4c69c8c271802321c704857f1c3a33543a38a531d1e2d7c7448e751cb6327465e8e291c56397c2e382d904122322171c979102e1094289888105c61f1460e8979045605e421285ab0af2313c2c588d118fe0aac04d839f006a3a6a171c2e3183a05e417f8b531b8a1b5244dc5130f8a20f441d85a5162e24144e6407d87d22b541ed898d16aa30a42128a17057a2f9c03e85e798fe00bc60e839f06ca3a7c2f346d5969e179e04d8c4e87d32d5450b8c5e874725e42b387c1120e0de42f386d484e333bc13e827b1a7235146a08d5d0b5e32a45c08e2101661c1c393873f18660d041388e1d12c60da47048ab311350b4611586410f7e109473d8e7d1b2e329c0678ab10186031c576803b0f061dac34042cd85da0fa2165cad5097e33bc13e827b1a7235146a78d5b1ae234246528c01184e36a203ec179084a0b4421e8431074601f463f82a7190208d4166802f090211f203ec17900fa0b2c1d189e898532b5c12e8b7387b20f6c5a942e3806a0b8c1554b6f983a25c45ce8b7111a21f625accb6f061523ce2088b7311e52c2e5858c868397072c5ac47298d7a2c1c503872895232cbc37d49cb8a66226e64384c10d751a766a68d410d3a355c1b6469d9c2a38046548b811c421cc4619874514a6321c704857f1c3a33547398e8916be2c8434e8ed500fe3a147378e5b193a32f47148e2b182a171c44d82d9165e32ba1b6c36d152235b426082111395206e6168e5a898f003479384c706ca206c7284abf95ae03f455f41c388e601a40e1444581fa0882071c0e308891aee69c8d410d760db25fdc23703722af25f2ce751d1105ae689816b1a292f8669c8aff8c5e2c1c6998afe9777076c03b857495c702740028ae28b2316445f041fb9ac6359410281fa8e5333bc5838aff123a327a376c6270cb1095e56c83a704ad187e04186ed0c3d1c9e3938728858330bc160429f853e30a2352c6a515a91d3e3a78ad495772aec56b462d82f618b241ccbbb15b11f9645687e4885b10b46b344e9907213a25cdc24717352e460b98b908e432fec56b459f916e167a373c72115ad1b96372898b0c7e1402363ce8309bd0ff663184de81f70ff407d45c58d8e1712202c94b08090cce56a86e70aca1efc19946a59a9e060c6318d871b062f94352463393c218cc5ce4dbd89ba1f642a68202973325e42b385271731185e4af861691db03f44764aff95fe17120d5cad502f206ac311465795aa2a243df86568f2b1efc369879485330a646de444f81ae2bf21d2c39f072a113a1d1c3a508e60c941d18ea5979a2c42526ca4d1791197e32f82aa9d470af432f8be69d073a0c6314ea1873e0a9c017830b1b893a662718b10889f2b743d3844f1d312f261bc87d91792076274fcd931d3b12344134e9b831e30745a781d9042201f274cca751b251a8660e86a11a7d3a5e06b81be969f0de428c8d8f00da153423a8b4f03b208442714e9585ea0a4a350ca7512150ade35082b688932b5c115844899970bd41ca8cca80fb16ac239807c9d2712346fd422195ae08ac0c08220938b142c445447188e22712747cee11da6)) (q (ReplayFast.packedGroup 6 0x21fc444844b01d22d5440b898d1852285c5448c5b074503a656a8e9f091a11f2053c599142e1efc678407d8a32189c28b404b81321bca01fc425142e012c4c683d916aa0f6c01f845b00fa3064131858b1a7a029c4af89611d420a9c1c58b53005e25fc37983f503e2137407140a79aaa029a071c79f0dba2fbc52c8a33104604fc4eb40bb950202be47d87c118b6317203ec03f0812263402584251852306436e8aa117aa2c2453b85510f3e16644a685d10cbe17346aa803b07ce130c15384fb0da239fc1ca87ff0a3203dc251867d124200cc653406b85820ce2020ca8f0ba100fe5aa83c91dc20f6c1ec898d00963bec2128e01142e33bc13e827b01663c9c614806b1d22306463985510f3e2a54358803f00d630640258c2916aa26342128a1700f900fe733803f05fe162c65c8c791a7a197c61385f51a8e350c3838d5d0b5e1c9c05389611d420a9c1c58b53005e25fc37981f11af22584020879f09b23b4c53a8e010a2631bc69f820d16a2365c3fb88db1046394434986a4814f154453a8add00760f9c26182a709fe0e5442084eb0fee20fa03ec817183a01f43cf855119963a8c16385a71b56374a03ec07d12c225e463f87c3149a027c627407d80fa169c74a8dd280fb0e946558adc80d701f46148b5508120f6c0258a75084a285c2a8879f129a03a401b885515861e5c05380af136a062c0358abd02622ac43fb80d701c610242128a1708820aec1b186f30f8a08241f581f118a2074c41180ba81c720f45fc83730e3e05e45fd848d07da0d9454d814707d6300c21080770e5e07740ed828f01c503a64a68c290b32012c3cf855100fa109469e8add1aaa197c01d8ea3174210242128a1707d6300c21080e90a2631bc0ec819918aa19f205dc0bb0d5503ae0bc867d027a050c31181ab035e04ba03ecc2915aa19043df804b0da610241ed83d914ea109450b85510f3e16644a6807d006e215456180a7136a062c3a787f701d602bc30581311046052462881f10d521bcc28a8a9a81d705b40a48c510d5e1aa4411851503e22cc203ec94d0b32012c3cf855116aa19041f586d3131a29d42128a171aaa300c65989a112560764313871e80af12342128be7058e0b0c0f1404b9df610947008a1719de09f413d80b31a7235143838c2916aa3b8426c898d07b20f6c1e484091da601f4530845d08ae015c2208965086610fc4168e1501d612fc0258a7f097a205c65a864313ae0454215817d102e29fc1d1417d848a3234244404b9cce2a543588bfd1a8235742d78727009610fc2198bcf174210ac0a8814d1776077c646404b9d2230642c584d5190a32e46398d790d7632a46438b811c1238842bf8e1d0e6233642bd8d4f0d7a2c1c2e38cbd19ae39cc3aa87bb14a62d7c3b38b211dca3bcc2da877305820ce471e85831de23b8c76a807f18ea26943c68c2b1c5238ac25a82d9009503ae5308ad515022b6c62d8cb5153a2a5c60c858b0f82149c634849f16ce21ac4b5872b1896275c667840306ee1a0202bc07d08b6115c229845d14c20f24769840907b60f644c68b5509b23b846148cef04fa09ec0598d391a8a1c1c77d84251c02285c6808d0901d612fc0be8d4f1ab635c439381a91cce00fc70a8057084a285c5508ba1107a20ec1f18a571832162c497828b08562a841158b53044a02f42ba824b051e090403b8c1104a60edc10b8dd709761ea4266896e851729743d487c50a2630445128505097614ac0d984a50d52272444040579d223064215858b190a32e463987c50a26181417386bd184e300465286fb17023824710857f1c3a1cc466c82551af232c466b8e730eaa294c3b38c911ca20e5463f838b00d625fc1458057179a28942828bbb0c860a64071457b9502316c3e08cb518d2127c435873b139d13565a988ec8913188c1258c1a86ef11443e94299841a288a12ace01097e33bc13e827b1a7235146a78d5b1ae234046848605190a0b9c6138c01194a2e0405987070e4e3854710873119b2144c2158e911cce3b841158b53044a0b8c05e8e95051e090440e8e51104a094c66a874504aa39cc5298d130ece17f214ac1f11045094e0718c8d03b5078e4aa802f0de506a66148b55131a01f467e417d942e2a043df8641139e27540be89e10b162d9c435899e81d729842128ad50af61ba45408adb0f7e19042cd89d5029e03ac3ec8c190186031c41187810ed2151c6ba407d84a6066456a8409084a094c416896518522d5403e803f1c2a0f2476983db07b22634677827d04f634e46a28efb142e05440a487bf0c8219f401786f303e2062454a86b117fa35040d4822b16a608920d4cd79052a3a4449f8b3d10760a620ccc48d02f210241ed842502a205240a6867d005e1bcc1b2807507da078c0d4819915f90db63e082cd092a162c63442e396a610ea14cc823161d0a567008d4d1ab62b544a48ca9170233bc13e827b01661c1c3938d57084a19f40178f2709b23b841388e5108e611f40308495091211dc40c885d13c638ac3a0889503fe0d7c19b8299052909c6710873118662fa46438e4d1ad9094e6148b5500fa00fc70a8e671e4e0f2476983db07b2263426c8ee119de09f413d80b31a7235143838efb1c02285c6808d0904a612fc1f78e5106da0fbc72884bf19de09f46808d091e4e13647708641152a32cc19d8c2704e2) (ReplayFast.packedGroup 6 0x62402c8077103a270c2f5850f1672074c31f82c508222a2c3308523171e1f645e042538056369454d421787121fe43b041239d0a2dda074c03300aa110441981011296200450b80e914ea2df410b858d131a0f641ed83c916a2040c3d38add01ee13bc0914217806603a45be8a7500aa10e44a58801142e2b544c683c916a223ec61485990f4e2b7407b8b9282072b5c5a9856a81d3015477d803310660404129821705fe03a44148a4a81d3200421c898d0792285c22081010b1a05e410b83db01d2123417f88271a32399c70a830919de09f413d8965152a1ac45fe8d471a7235046ae85af01661c1c1ec84d51af232a418e873f1da612fc419843f0866394408181010b1a085c4c683c9091a0bfc41387fd0a8e1a4440088fb04aa24dc54f8a990f8231a462e8a7b13c2084a12ac8331629040e6198d4f180203ac58a8b8b15422a7c54c8e211e4e0fb423f8e3708da33541728e7319721d1474486bd0ec62c1c7478e0b0205094e02a84390066285c61483c915aa263447d85990d2220cc40082ff12ea2c5464c87c1153e2a646348c5d092a2e0c53d89e104262e3c0bd81890de607bc0e9861b0285040e7198b7681d320cc4a5880112da205c2028889153e2a64447889301d2274c4eb848f027e29e408a851f07121e6c319810317821c445c78851061613340f78c94842f2b5c1238448842726b45e089f10c362a3c6b981d2841b06940cf84f483c7282430441df931618fc625847709de333c57d41dd93721aa20e6c97f172906be018867c8353177433e417d95aa18d43a688f282db243c48b4151846e183c0988bc109a6314470f87d88287208c4b340c3931a0f245a88bc280ab30a4019805516aa20cc06183ef1495030e34888331296200450b898d07b60f240a18833129620044b68817022a307406183891389050e17f848d104e2fdc3fe80f50a8e208c27481d30c7a311404484ef1126142c52d885b0d4e1ab44f889f716561f1c26782c306a504fe53f848f19d104ee1cb8325071e3a92061c8011296045460e8d930fb207645e487fb173a203c0af8547091e18f441b8b59104d01566148033142e2b545aa8691131a23ec02a8ad50f7e16645b34055993219043df882309d2030c59c81d300aa076208ac54d0c9103ae25f86fb19721af2074cccf1b79016e2a6890f11dd015e0c082cc80673064019403f8fee2b22019c03f185200cc02b805b16aa315c204898d0f3e154453a8425142e0fac5178d3d0cbe1f1428985f50be616e40ec87d90c4e18dc4ea80eb01d22b541ed83d9033213545198bee81d7154c4c1866917f21c7a03cc6d312561c7a02dc79f0aa229d42128a17086e332c4c6858b0d4234f432f85f50be60acc15c82ff1a6a07643ec820d0c6e0d8c4ea849500f1015e0198c29007e016c26c8c57022a05e4204898d0b1610ac77d8425142e03a402b8433087e05340a881cd03c1015e1ed83d90a261f1402b83c91da62d5420482ff0b16109450b80eb1ca20e5463f82a7071616e4017897f12261bcc28282950ae103ae6808e0119de09f413d8d391a8a31cc54a86b118f2309c6a08d5d0b5e32e435d8ca5170202cc38387271c2a388439884bf1a9e1af437d8e090afe336470e848d02f23b847338e9107d233547938e7308a61d5412a8a531af203aa08acc29007e315c204898d0b16109450b8ad501d103ae3b38e6c81d3326403ec7c10a26190441186b31752057433e803b0fbe213459c8b611b72113a02dcc29006626345aa83db007e016c03e80a7902e25e4569407d884a285c5f382bd1996179a02dca1718be2b5202ac61b0c3100ce6148425142e16644a6898d16aa102402a85510f3e34f456e8d550cbe00ec15380a7006616641d24033806629d436988fb022a24ac38f83ef00f900ce246803b0cfa03ac0198395007629d428c818b01ee128c65387d903b23144313863718aa1964288875f0986016c49040a79852166402a879f0aa210944a68add00760a9c6aa8d3d14ea2d544c68a1715aa1b4c47d892b0e3e189c0ec80f7072a146202dc6f709f9015626c8c29007e029c02a805b007e2d5462b8409131a30a42cc8425142e23ec09f80551852263408a8a17007e315c379819901d1016e5258efb07de39447938e0119de09f413d80b31a72351438384bf1a9e356c6b8872700ae385473383c91da62d547708a950d620664680833b0596016c6138b811af230047108c870e623824619813a80ab00fc5aa8c57081226346148599084a285c56a88fb022a015409fc1ef005e2ce433e837b004e14540a387bf0c82097c35488230a7a314208aca61179d015601f8c29131a2d5462b80a715aa1bcc2cc83db06ca045470a818919de09f413d8d391a8a35346ad8a1711f6399c059870707923b4c2048a950d623bec2128e011e4e11fc21580e912ca10fc4168bfd129232e43938975162a1f0435e86bb06da2a7c54c8c6918ba32947288a7b041a28245c08d970df6388470487310afe38746198cd50e8a39cc74487631d1e2ddc7428e6f1cb632747148e2b00aa084c47140e983e203a208ac1f1142e1104074c8231771029e204803f084a285c4b68817014e00bc155837b057e009a053cc29007e25342cc896d128a2a845aa881707b6263450b86f306ca03a40c48a17057a029c63f8ad5072a12344138c4c81d3))))) (q (q (q (ReplayFast.packedGroup 6 0x27dc4d640ad861e0f6c1ec88571646094c379818900b2285c21c8ad5131a23ec0228801087e11fc21d80ad15aa1f0403b8189061e22cc49e80e7103a17ac4e18b831516143c2318b3908ea1044234852302a102b61c18393074202b20a8c7d9134d039e4598933127a1f0440e850f1672054405a4045861e10e456a8a170dd2290451c8a45116a22bc45e88bb18b623ec22e845708a61f0402283d907b62c8c56a8a17056a215c4bf825309ca1bcc52d805902a227b2022c04512b62b54540855101cd01162c5849f18ce2d9c3f5807718961c241a880ef040e01140ea41518c7e1e820a6ca8f0bd5045637f80f387b20f6c42b40f180062b5c07e818104562dcc24140eb97462e92063cc73190a320c30280c6819b163c5b340c7960e17845f0400395aa03c456a80c7185200a43df846716aa286432087771046000c24c87dd13a61cd44ef89e1093d031e0638a1917722b52063cad518521efc5aa8a190052263408a8029185219a433384cb01e6286c5aa8a19131a0f240638bbd1ca233bc13e8d011a123214128833b184e2b546a6827b1a8e356c4a480b30e0e0c3c4c08cb907fa329418e874319ba2dcc6bc8c8717161ccc61983b107160e441cd839f0c0a169c6398431087a13647698e671e4e3bec74887bf0c823b84411849913a6277c4f0852703f61e9c69c80eb1c16388c1a0827916ce337a063cad50f7e190428986a9022a208c24d849915a6274c621843b13c203342d38a230ab6031a08ac0e108ca031e56a86410822144c2f78997018e11a451140f3805230a456a88b71166208c078ca19177103ae6398d011a9a2b546428cb90e51015611b8aa680672b543df86d302f900a6019805500523bec22080eb04be399a075c44106123854677827d04f625940758a950d622ff46a383d907b632e46a18d5d0b5e02cc3838a17100226346148439079203c417f848d104e067435d8ca5063a1cfc26a8d79190e2e2c7108e3719b234e425f81791da61364770843f08663a4408a80eb142e2634614843901e20bfc246882701e6066208acd4f0d7a2c1c7058e1d193a335c73987550f76294c5af876716423b9477985b50ee60b0419c8e3d0b063bc47718ed500fe31d43c68787185610ac0a68245022a078202dc05b0fb104560f58d6881e32b54614898d0872285c3e0858b01e204ec73340f181d60f641ed8cb91a9a285c2208439131a0f2461480f1100229d40ce40f19a721af41848e1512ca33bc54a86b117fa2b5413e827b1a8e356c4a480b30e0e137c652831d0e7e162c3e08c8505fe23ec769840709b23b8421f84330202036c0748b8b1c4238dc66c811508ea2984231849518d20b8c6bc842b01e104ee4bc8cc8822b0bfc26c83091dc203cc23f842b1ad203c411a8d7916a6090c5e240e992ca33bc64380e91af230ac1158c5281e7162c3e08b67193223ec48d8a8115b602ec62d8c4b152e2a744b5852709de077c34089ed0ed229ca078ce911e4e11fc1a08d691c3a002470581fb160d036e614858b19720bfc1e48ed31d2206040c4845d041a35e43798f271a72321c35e8b8b1c4238dc66c83411c3a382c583842b005e358c102867d01b635a2075cc29080e0f6c1ec843f0872040450b885704a61bcc18581f103120164048885704a60c2c1c1895d15aa215c129830b07060ad407983a100ee2f1c3e0811515aa03ac1e1889301e224c208ac47f015b056c056867c81e318fc4f640eb930e2a0441c8c4a81cf2b5436987c10b1623ac43c402980aa00cc50b8b550812101c14780e704be10c421e898d183a30a41ed87c50b162dc460e81791a5200a417a847302763642014c3790f8a256c0bc88011b1e045428c847514d229bc0ec8bc900da0844453815f11522c442478a8503d207b4271882715ce2a3c185879b0fa600a40d440e780aa00cc614828f02f23bec203840907922d544c68a17091a0bfc41380e7086210f461b8cdd0762163c1c580eb12b6200468c8b5118462df470287a70a4e20a42fc8ca10532069a075c0eb08e604ea075c95b1002209c27585470f8a144c48d887110462f7c38940e799de09f413d80b31a0234241ec83db190a094419d8c271a8e1c1c61487c505fe12344138e67097e13641e48ed31dc2263474888011c2a0c2428980e707b20f6c2898c290f8a0bfc24688270792263442b8091178e10ec37983c701e200ac307815113722f02073ccb70b160a2c6a7818307fa329418e873f033a34e40758b8b1c4238dc66c80e7089a1d14529876702ce35e45a982e3079a0f1c40e831b0529059e239844d19de321465b86bd05fe3a445838e0b1c3a327466b8e731d122d7c5908ee51de616d43b982c1067238f42c18ef11dc63b5403f8c750f1a1e1c6898d15072a05bc0b3838b066e25fc03385050bb9039e2c5895b1236144c3e2880101ce13ac2a3882305060ed44f6429993ee100214ac819069d06762c5895b16a215443cf8a9315ba218c0ec87ed108a0672147cad5131a285c614828b92360b445dc426384961d2a12fc9790c29095637d87e9056d078e40c88f506a903a66a68c73152a0cec26086bd15aa1bec0f182b680ab00cc02a80e904aa0f641ed8857080e040412980910de509561ed83d91296215c17f8a170872263456a88fb080e0f2434888330202343c2d289750f82251412986f303e2) (q (ReplayFast.packedGroup 6 0xec3cb85ce83ef15444744127902e2a1450889d6824b0494093871e83bf077c0fc81df03ee0ea20fcc3a903f20752032cad900ca34ba12bc2570261055621281550cf9101e017840708d32bbc098438792fe25d41c3446792f20572232c10d148d1156289856e889f141c35c837487ef157c4878906838305e40e0421d84961efc10e43a9886610fc572437b87b60c2a12cc425006e014208fc893130901c603b856703b5016e21280710a2220f44b68817142a222c43f82d30b4623041d4894515422b5c53f805b130e144441e896d102e2854445887f0b4623041d4894515422b5c53f811f081e10dc58d89cf0d2e221a02dc25906f600ec22a839505562b6413b8a61156a22bc4c3805b13a10ea650a850f0b4601c441e83f70752205c4b6842506f50fde3348ad7023e168c4b683f7130e29fc55a84251086307c25e8cb513c21a5c294437b90fe222c12c82d306f501c641e896d118201c44a18a150a1e205c445888d112629fc227899313c218dc4ec444f83b20adc2ae80f70bd901c6460896d12a620f403883b915462512225cb5708c5112611587e6851f1efc24e415f851e057a20ec8bd0bb5102601d85d4847b0ecc11e4407805e2ac2202c4bf123a2b52188c58d12e20fea0e6c1cd10660f6c1ec845b19850a7e1c484d6839b116c22e83db07b2215c2a1839d070616941c1838d1542073214cc23b0f3e120a071c58b01c509f614f8d1304f609f46778b251a29072e01d84c281870f44061418d831a072a037c01500dd095612a829882870ee40a142f986220be2200c79f1b090b7e18882de8577022415d41fd83fa2b5a06dc0ab01b50e4e3d2839285470624151414982922b5a14ac8ab05290ff667c8ad687eb027c57143e9968a2b5a12fc7b104bd0f9e458859080cf019c18d401b8036006455940c9806e03220ebc24b0f82075a1efc8cb11f1011e5508bdf008d0ef628f868909ad011e1de8c70807300e40238b10846708bc11943c394262a3a1dbc7a51ba90e964f98a8e874729a45378ae687432b64239817915b201a41968631010e014c024439384762b021c7c09f0a4e07642ae85ec86f700ec1544377884a2bc21b6c4250aad0d8e3e08a1112ed09d620e827486ab10944158aae86a3019c58842eb95b20bac134862a869f05cc11585aa869720cc734433b845a11cc0c08b12867313dc0e942df85f2321a03fce8700fd0b5e5a881d885ab1e5c32f41e783ce07a416a82d705be07520d7c1af03a90cde11b8b1284af201412b42e5884e0b92027c053009e2a92197c7c306f1050e31e8142864b3b8476b8ee317ae3bd465f431b95b22ba419743198aa225342e843098f9a16342ce42f9952a1be46848bfd1a860c64363829885cf1b6c30642e582b200c43ab42d9811227846828ace85a31f645da85090bd10b2e08084330583106c20742bf8866103a0bac9ed0fc901be56a817509c601ba15dc09b09de175a12ac62f04a90ade4bc855d120d0a8e00682f900c21eca14cca950df234245fe833b09821aec69c862f056e34cc37d429590661012147c17915a90a2e3ff81a2846711ec1194289875e0e32141c8b519c509c6619874484bf27e430b425387620bfc620406f80de213a126c62513c21c42122c243049900fe4c4803e8427193c106c97f071508163ec89ab1b2a0f7a100c7a51bc50126271804903a907f63d28a2f0b0907ee26588c283bf08040fe81d4835325945fe41a79df616d20cec89d09ba15345a34059831201620ccca75136d05f62b38379101e2a24483406382f60604305404980c601220b7c05309c5059e3ec8b0482bf3a4c56a415d8f8217920abce6718ea1eec03f8b77198105362cc87a5105e13b43ec41498dba1e742c28b790c2103c606781d481d3275c5c189d281cf0b8c63440db8112189c03c40ad89de17d42e7407d8bf602c2022c1490f45000e212800280131f0462e400380fa3a440228e0119de09f413d80b30006259460c8a950d622ff46a3870715aa35346ad89490e4e0f2450b84390882263447d83db07b23bec21584d91da600a41878e151dc210fc2198b2301e2162c6428cb90f820ff46a1813b194a355c7338b81001226343e0813b11f6290451c84570176316c4bf82e312fa25ac24f865100ee333c721834a80133c9c0048181031235e43798271005e1f44728400988fe30e40048d5902ae07ec067867d104a00bc37980db1516316c6348a0f05c602b206dc96519de2a543588bfd15aa353413e827b1a8e356c4a48ca5170202cc383872708723b8423184c7037234e407440ad9af21d0203ec00315aa285c4c68029164603c445988b7127224f403e4045879200a400180f108722b5450b898d11f601146708639173101164b28cef015a2a543588bfd15aa353413e827b1a8e356c4a480b30e0e285c21c8441131a011477d8801061213641878e151dc210fc2198b231cce036c56a8a1708720114591893d126622dc459898d10020c3c073893d126624ec4c6880102f606040c486f303de00bc05a867d0f8225dc144815d0c9611bc3d488fb18d231745c18a7b13c219644d4872d13e2053206dccb90f82162c1fe8ca5063a1cfc06d847f11f610ac6b48d5902ae08d406b82a3071625fc6338c6913c22a2c4d3847508c5039e47d87c112ee31a462e8a7b1516278423184750426) (ReplayFast.packedGroup 6 0x24dc49f84fe8b0b18e42c246a5927616445ad44ff89fe21fa350c3ef16151a765358a7115cd05360a687108407162c04e82028d230e6c1c5464d9cce1d443a28e73089a39445cb43f3875638d461983f2868338547048e1d1cce37dc5fa8e35186639cc7698e670ea2294c326834084af095c56c464d9da61b0c60a84d90c99095e239823704ad1936152864c84af2b6401b82568a7f35942d18d628047008c00e853e8d17027c0558e5e8ab3306406f862e8a83167c3eb81d2884314340fd42e78ab21504173425996be3c9c5df40e991f624ac3e086d31b9a19b40748561144d08260808425006e0e7412c82a704ee2d4410440e58202109453a842100ee2d6c072867d0f4618a434440e5827a0392344c54908420dcc723420983b208243f9867c8cc322ac3be465f8b8e396a060c0c103b1080e04f82028ca3063c32842eb9a9e0bac56a465b96e633722abc5b902ca32a42ab43f987f2103a1a2ca750fee2c1218dcad903a211f41518061068a0c6a328c2470bb5002e0058ddc8937216456e440b993a37fa175ce49093504c67248cc68183030420540a58cfa00dc20440a195b20e5417480370142028c0528085198604c440282ea8c9b1d9c51e457f806e00ec2bf464983261bca31ac6271781102e20585d48b0738f477d85828bfb2dcc6bc45eb930e17f2292c0e714ad148e6398605021d13ae1e88d228937355c29243f39ce61d1c7448a5316be2efa1dcc5df1cce39ba1c2c0690fc1020e6498384800300041dc87e301050cf6550852286032b5c67f421992c20e5427540ef9c161c2a071c803162101ee12587c10431009601283d080871b7c64740258c9201ec50a85131b5e114c22e845708b60f6c1e48043102618d456a83f303ea35ec21d802507062b64440896114c2039c3fb84eb0f9601b408d83011c5e30a2021c1f516a6009603d8a150a2636bc4098651098a109456b87c50b16144c409863515aa28541f9899500f6124c07782111b32277c5198a3b1456269c0718e250c06035c11d840100860092077c4930936149c2948d5112fe01dc1c580ef12c20e542f5833d15b20764530820709c61934275465195a625fc1c5839515b2039c62b464d80da2c42324ca1510260fcc4ca8a7f196a313c614463595021772317c8570dfd18ae4ad8c588c4b0404212882c86a307a41a84623821208ac112461b8b16174a180c24b0f8a086208dc301023518663148a7113f2268a0fec00100f61bd40fe46178162162c2fd8d508c2b11d453184628c23321430285d88c130db40268abc8bfb29840738ada8bb72dcc11245b984f6060a2d9c5a30cb116164f086cf0d99148e56b85a50ca105d60ba81d281d703ac56c41699bda39244f340eb900229d40758c2282cb37c413d8707030605a2094c12915b1038e0718ad6821f059408743ab971636ca1aacd6f194909f613e8d46816709f4059427b84f6351a17cc52303a5019e0338ad885b3027416c42558db2176a037c01900dd050e17c82548107020c0a142ab81ae0aaa0c9c48d03260c1c231403f915a00fa128c2310b0905a66548be282cb094437c416382d2058c0b2836681cf039c50d8c29147229145248a410b1616cc3e28a1506aa2dcc21d85b881cf17f456a8a41185222f45228a39077207cc31f8ddf0202354c3e0858b07a210941ec83ab01ce276c4ee84c70ca225ac6da45fd83e630a42c58a491482377c1ec84d51bc114de56b822b0a6d039e42180e68547004c15145f7942a196c25c81d88bdf27940e945ed95b20ba459a45eb95b229843fb80f48bcf2b5c41183fc887310e45ad45e595ae162c3c445e18026003417982928bbb190456345c7993a32f460585c68bb7199c623447b845619921cbc38909ae285428587f8847311ec11c83970c99175e5b98a008b9f25fc4ba838a8a3708dc28d45b9944a144c28287d908ee36642d7c637133d07764d881dc83ef17dc3d581f68b5727ec126449f91fe127a2d1c75903da2b522cdcefb1e4e0f4474783c8858310c4160459195b236fc0144051806e10941ce80508b0b04242e5457f8b32370215bc90f056d019e1af806703a915ee24a84628ae3256c4008863015a001c0ec456f902e285443342fb95b20bec408455f8f3e154453a80da8aaf2e0439f8e21186630920d2cbad190d067e0c081790d262b52097c19f034a04ba2a9c81309090a3617a846282af26341e889d080bf017c3d941299cce394c72d8e751a561d8c1468b7716421dbc0ab4111822204a423b454380da1baa124c24104922b92295ca171201148e40387f11929147e3e685e48a2f0f645a945118c6e283436086b289ff2034004431b95b20bb4239831a89f7001427d44fd8f7217aa27dc089158913d645b8c988407149c10144ef94162a3a1fcc98d142e0fe44eb44e983ae2aa442f44df8a4e1c5c1fd44cf933a03a63ec80e883af17a42f6807703ad133606b8b1d175e26a2263c9df13c23172069c9870175029e4b887c5014e1674289883d1076158c0698d5f03a5080e3cf820289870764495855f0e9113064bf8971175512d60f7847c895b333c2018863095a185a24fc8fd13a112764d68b7f135112661ee8ad8891f29d46ca8c650e21122656c835f0635080e2a58202855f0e9c01b87ee83f30abc4b081f888df102469d42ab80761a2c09741f98556))) (q (q (ReplayFast.packedGroup 6 0x162c02281170f3e15444a683191baa146407b8447192e02142c8405f808a017c03cc2e900f1017e0168bd300bd02162cc8aa10c521e745848319029a097c53b83a480f32dcc149405f808a0f6c1ec805f16a635ea02fc04516e6011402f806591da2b5202fc7c1008a045c289858b162e2dcc03b82a301a500b60168ad5091a01140c78247022e0f641ed8b5307fe06d4112402d808a0f6c1ec802d16a60bfc06486290f82162c1498499014500b606486e50792011428983d907b626342d287c1010a02346b58975181e2c5c6bb85e909ae01dc44380cb005a18a43ce8a750516150403c81ef030201b40e883650f6500b656c82ed01ca11d40c080db0b7e0f641ed808d0f820f2431486d3131a0bb41d3814708ea29d40328b6b0302017c23186f3092a00b443c82a9030e0522072c6291782051a042c7c10b4a032437283c90da6144c4c680e515b204444ba836307de303c54684c709f617a404284d70bf204f40744149884e26a20a3c6290f3a1094582858904ee01e459b88df063504f6505869d0c5226ac2c489f91cc221e2088c0c9008a0f244c680e516e6295456c40e58b3218a43ce8a75051625342a883b700f103261ec83db131a011408b858b01920bfc5a984250526210c21d8ad911f6157c00440db871202b47278615092a0442064c7c1008a162c28983d9131a036c53a8a6b14e22b64176897506c62dcc0648615092a17a42778c6881b71f04022858b022e144c1ec8b73162e01dc06480d301ca1e7c4c685130b1625d43e085f100da036c4cf88fb0149039618387b281a710943798465005e103c6d240c9884a045c105819508ca00bc20781470cc902b63ec86350711028e1c08d7b18ce157c56c40a18b3225d406940858cc62bca037c24f0479011621c813d0dba01bc022879d010a2a8437f85a71b39021609e80450cba0522022c06f027a04042128085008a2a8405086fe808b162c09e86dd00de00dc2128101008a2d6a042c13d084a04040378193010a2a840648558810b064c0378425020202b437f8559010a028a056cd6b027a1b7453189870a4a17ac056848d032608040378037084a04040bc89750a260e7442182a910aa31bc13b8209114a135c44089b3134e03943108c02832704f4100898714c620045a88192840310a40374193942a27944c386dd0f3e15444ad85e707fa0aec1f8869b144502b61e88ad5027a01bc0c9879d067a1bfc2d382ff056a25fc0564193840204f456a806f0506045209ec203027a0fbc56c413d80de045410c82030fae04f45fc81ef042e0c1c379413d85fe064c28981ef027a08644ba87d70b4a080c4c68a75091a18a43ce817907da06c4344884f03a6207412b8500842f05ec24684630de6085a12bc24b19cd064e10c8203091a0f6437987cf0326085e03a81b1109d080e037811500de2b5410c8ad9074e0bb409e83c90dca1f043698dcd0c521e742d281011a6e0bc42898663153e2a6410b8ad5027a1b4c3e085a505e21e7469b86630a26086456c86e5040601ba10bc21712ea2c5c1688c0f090a158426b8daf1312285c1ed8287005a325c4d4871d04ee019412b428783ea1bcc047831a84af2dac1564219827a01bc08a86e50f821b4c3ce8d370cc6150210bc9fb0c522b5436987c11b9a25d41b188331c82144c26b8683112622441c487ed0b0a29ac1de4203986e0bb41ed89371c0607d4242413d827a08060378ad9020210941768256827b01bc08a83c900de374453a898d16a235ac080842510860e7417f8513006e25d409e89750b4a29d45a88d191066220c10b884b111e03b44a88342827b0aa4637813d12ea169456a8008808b011430140ed8a9e2a6454f894b0b4a24ec5ba85ff01ee03b427e41a98a261aca09ecbfb07d901be0378438815b034c052c101084a210a037c3bf015a029456c82e9072a0e2c4bf806f0b162a5c54e898714661f14143897f0a26141423b85730b5d029603784c5077e01bc05683c902021094421898716b6162c53385510a261e7c17f80e7146611740148d9904ee2d4410c8527071602944bf813d09d102b6182806f87a20efc17f8d7907e62b541e482031df60f6c2898ee105fe3c9c7488d6b015a162c2788e010c5235ac70a8a751df613647698ad5091a321429181a905fe3a446f4879f1cce10944c683d907ba12b434788e50d0208044b085f316a209dc46988db054e39f4728802f0aae0744011806f17d502b626c8c731bd2321429181a90b7232a40b28ad51dc23c9c6778965131a31e417580ad1c020d044148e50840720a456c40ad8aa2162c3cf820312b602b42e68859088d12b6314858b0f3e29d42768711040a186c10989570f921ee4256421384261412223ca751b2a1f6422343f38b160efc3cf8d790da60a3c1e484d91da6162c28987c1137e040477d8ee118e637a46f88c850a4606a413d87070c0a0bfc748879f1cce33bc212898d1ad637b44218b6311f632a418e83f30aa2157c0ec8c6718fa37521f9cf2715b2394c22686a107e513fe3ff8568877f16640cfc79f077e1974373859715aa123431483eb033e33dc1df86e70c71067e56c8a750fae074c5fc819f0d110efe1df84ff19ee18e61f78ad4877f2b644a685511b8e29d43eb86a50b321e7c63583bf19e513fe6b585990f3e1b4c2bb86030d2a393c34f8a150b32) (ReplayFast.packedGroup 6 0x28cc54b8a9d05fe34042ec87c50b16144c77d8ee11b3232ec7798c3d1de23b8c76a82b5053e367a10cc43b1bc9054e10c804318522b541e4898714c205e407387c50b16144c0848b73120208ac229844908762d2c0a98505144a00a43ec827710063a5c4d34219808630a41e48219130e29842c588011ac231dc6e486030a4a2d0210cc2191dc20f4210cc04318522b541e48ed309b23bec69c8d4f097e321470a8c730c0235046ab860518c233346bc8b07166637a46f98d1d1c0e34447058e3f19f6399c738831d1cf2389c2be8e770ec6053465d8ef3187a3bc47718ed51bbe13142128cef14c205e407387c50b16144c6808a311cba39bc10c8e91129a304451a85fb03e21bd42a38b4d1c4a22e420784530de600a42c88401005e2cec66884688433086461f82b59cce396c737808100fe345a14fce670102113414f425f9046097a156c5470b210a7e7288a61142a34e4040807f17a10a1e69c8909028e39ec73e89631cde247c64f82871cb50a565998e5a850f16a459940c7850e031a12fca15076a17ba0a9c24b0a26285412f828b0d6a09cc29381530cea19c434041538a26285435b8b9b1b361a1c33d89aa82a318dc1a640c79a02031a021c0431852394c56c8d3918e618046a08de91be6347468081511af21c0c6548e791866321428986050f8a17641e88ee1142a13646ef82951cce11341f78ad51a9a2a1c6ab8c311bea38d46db8efb1d22054c0fe42958f8a162c67288651b4e205c56a87d904cb05e409f815682a70f247694151808630a456c818108e60bb4231844b092a331456a85dd1b5a19044098265104504762c587c51b4d02866398e30808730a47298ad91c2a34e463986011a8237a46f98d1d1ce2340402185991542028456a8d4f1c0e12fc6ab831d1cf230cc1e88ee109b20a7c733844d0e8a0ab46bc8bed1c6a242464285130c0a1f1426284b70bb230446bb8cef1c020a542fd8e5b19a239bc64f8beb0246054c177811d02a2398c77d8324855b2b6461480430142285456a85990a261f146ef8e6b182217ec6688047055a0d3c115842515b20e542f681d5006a178c33242ad954216642cb83e3108d011e4ba8833008d0a7e2cc80a6814330a40218aa10b321efc37485c11852010c55a8a15014104a64948a0712520d5448e8c9f1915010e6148e5315b2385469c8c730c0235046f48df31a3a340474883d11dc228544c384d9089a0ba41ca858b166a01e46bc81290e0632a454e8a971cf23bec1c58c33190a25fc28986050f8a13145a18927194617646778ad51a9e17ec60f88311c3612fc6688e671c6a2ccc55987451212396c5a48b5f1cde1e4408e80810f26010a094cad9185231cc6f48d391be639c43008d1d1a820f4403c8d7905d20e5459a858b089a13644c38a151dc23a447298e151a020a7c56a8d4f1c0e12fc6ab831d1cf230cc5f68e350e8e11cc1e48d31071632147698ab312fe144c30287c5098a141451285d919de1f642d48b49183e2ccc77d8128853f2b641748395130e28546148e80852b38547008e091c3a2b5425f8d4f1a7232c2063c0c710122c1a147cd391a0233344048142850f101458342738d6a14a2133c1db15a237aa12cc641142a144c3e6852084af09f40c1425584e60caa105c8ab0415085e5af80811976085a127c00b15ae02540058ad701fa14da11ec97f12ea1e3a11cc419057d086665d8ef30b6a1d1c0408a531daa054418b417d92e222ac0be420b9512082a10bced51de63b8c4de81110405064e6888e090c9a38745298c9d0ece38fc0c9420b902e25b41fb41959df60652104c9651b41080e087806a840339dc7378a5302920802032c96500c908063b38b5f059107f63a2890914a609620cac19500d5064e09e8b5f032601aa0cac5b5021d064e59f810e82a70c4c743826682a31b7c3b7414d96421dba0a4ce751d15051e7398e8a816702cc383413d9e4e1dc2088cf2708b1043e79386d681ef01b430640ed931a13aa037c49100dd03a61478ad681cb164c1ef40db870a2b62069c62b15b103260fe8ad6815b1f1412a40a3867a2b5a046c423047101960878bfc80bf30cc3a3400b879235ac1ec83db0c5e26340058a751ba22d44016851312f2169402f8d1900ca03b414a405f91563744080881714ea0e7401b842516b60aa442188cd110224bc3b288a502da0542022c8930159002e1ec83db15b20bd47018513005a002c40b808d0149002e2128ad9020200b440b84390a2625e4421887f183209a41ed82f51986011402f800a811b25e41e340858b4a1f04178406592da20cc14f400b8b4a109401b8101005a205c4b6883d1806002c56182af06ee210c4c68af70aaa158c538827718de22043ed82d6801716942128101102e25b46018377108626342b18881162e228c44f800a80bf262c21280370202205c1bb88430c6622040aa8578808b109401b81010a2600b440b896d0792210c4c68af11586220444f8c6f114609dc30c85a500162c5c6be85630c66300a005c7b90686002c4eb402d887201140428ab7008a2dcc0228065008a00b402f8ad9010a162c3cf8b4b10c615446ea87d9084a045c54087c105fe0fe40a980a2810b00b402f8ad914ce26340228117116a2f3c1ed83d908ba2b541238085011a08b41124085805a017c56c83c9131a299c45a8b0914fa)) (q (ReplayFast.packedGroup 6 0x33bc6428605069a0f2426c8ed307a23b844c68e151ce234047488e6715b239442a88a75024a35e43908bef1c2232a40d28c6b06822bac3fb837316a2294c3b3813d00d6043c0d38cbb16be242405084d105d23802092c03515b21544289879f142a162c5a982e3169613ec5568c6d19da07643bd812482bf04c470c40239cce11341aa874306c9007e56a82dd05c2008c361879902bd006e00d801f04fe0edc1de8cde871f00141c743f7807e07ea17bc4dd1d1a100a060c4b901820bda1f9cad914ea13fa092c1251601032e2858dd5073e36ac4bf87c311020aa4065840886fb2b6453a8c1d06f90f8622885d4870b25b42b743559c2a0d541b283e114090d0e70a8e3b068503be077865e869f0d3c61d838487e339bc14ace1505290b7e2fa8a4e8407184c5b284b8814333bc6398de9164e09ec1a68ca91c2a2fd472880a105be2b62088c1a70222080a18bc31703a50f7e12587c509510d0e20583e10685079e27181e719e90ede1db8ad88797050c71643bf95b2027404f83b11b562f2a1dece3915b10ede3ff891914bd09e6700881a82d334e40b4414382862bfc705827882fb026c055817c841337a41048600876b3bd42e441119de604421d3cef30ee5069e77981a6874b382c6fc413d9df604f21c4cefb0b610e166fe8e7686e730cc73b4365919e1d121aacdfd0e890d3e6fe8746869b395c5b143438b8e37fa0ffc1ff15ad05a60b4883080c3018456c42c98da60b22039c43700e502160428ad681cb1b8c072416980ca05a21a0c31d1cf10cf665487031cf10cb64558c9286572b6453a8d88864b2b644a688ab0b3237546c7417795b229d44598b8682e3256c24d416b9a2634540b5817080cf17b4033406180c205dc0b741ff94b219ac0ff4321812e178218dc50d0a3d0b7e48481471cf639f44b18e6f123e2fac64f8e5b05be30b218bc4e711c90196032860083ff109455740ad99de02b40638b070c4a07fa189ca8905690c1e733844d12110c16220840e85e71efc6e58320818f031c056cc73190a38c2023caa1015a011a12fc7c50796144c4f2825e85e315446e040a19bd22c9c13d8e5716c632a45cb8ceb01420b7a0d2cd4f18e6321472b81a485df1eb4314837285d3256c6ea42d78c82285435942618a12075a124cad904c20922168c58f00f50b2654486410f7e130a15fca15183a2632124c9af0c8906966ab81a4845309241148ae482df2c44318816f065903f611580fd0ca10aee2d1875a856b27846c040d395b2039c06942ad942a288a150ccef1cae34e44184073942e307200ec49502ad006600c8ad5003a01cc58c8dfa80df10fc037429f8b161e942764297929a28d456b858b0dea1074325417395aa091c0b980d8851f0bcc1ca838c840309145b68bc4819b2b5c07e82010a6e092c06642198b160862143c5f51ca908663e08b668403111456b41fd923e13220cacdf31ce1064e40a89d0830b1b2c70f416398e61842094c44d02522b620a6cd3912c60da446481298a7e2254565404382c61f54412403598520f4401a804281db19e407640a180461a2c2994043942a263460e8c4f12f232d44828574806b0f440ca8641142a010c10c86670cd2162c32e8425171219ac4c688fb006a02d43eb8823167207c429e86f30a2600bc3548c510cf900d610c865d008600d43358425029a103c0018a15032a263447d83c91da631cc6f48d391be6180468e8e711a9a34046778da91a82355c094831d1cf2190426c8ee10b163bec5c48e151d2232145b385130c0a028414786a91a22389c628867d052e0a847008192806b28540ca80430432199c3348b89131a23ec01a85131d221f5c7224035829a0fbc72889bb1da6065432084d9142a3b8402182190b163404639865d19de36a42128efb171219ac7338e151bd234e46f986011a3a39c46428b670a26181466f86a9030a054c0a18c51063a39e46888e271c6a19f40fe803b006a370c29882a5144a17d4364897d1b6a1a020cac219084a19ac557814d15aa12341f782190cba109433486670cd6010c0ca8e9105fe253405a87d7081e209c1568822832b13647708de91a7237cc3008d1d1ce23504703831d1cf2053456a83ef1ca230cc4dd8ed31a9e355c25f8d01043219746778da91df6399c0218e1504021e146bc8bed1c6a39dc1438a5316be1d9c65d813d1de60652100c4d91dc2053456a83ef1ca226ec76984bf1a7218046a08de91be634747038d4f043219746778efb1cce31cc6f48df30c023474738831d1cf230cc6a08d571a02385464286050142333471a820103fa396c4b1836916662acc63d421987a236b40a68ad5091a0fbc50a858b00860bfc41387c51506053456a8179091a1f1477d8c731bd234e46f986011a3a39c46a08e07063a39e41f78e51186626ec7698d4f1aae12fc26c8a151dc2162c7338043190a144c3028b5d17ba31843218ccd1c6a07f451b41539252383c1aa414d985205340218991004a0c820a6cc29029a162c3e28da710ca28544c387d9183e0f420a6cc290b16054c519814d0f0a28543e28ab516e6366410c414d87a234e46148d4f15aa12fc6428e1518e618046a08d570c0a31846668d79160e2ccc6f48df31a3a381c6888e0b1c7e33ec7338e71063a39e4713857d1cee010c1e48ed30ec613640a68a15098a33bc0a98aa11d22) (ReplayFast.packedGroup 6 0x16a4484829516be39bc65d8080814302841ed83d902d1028603c8ad90eea1db44c6858b084a040442183d114662d6c5208a2d196a00a41e483db16e609dc06f82e3079a0b64327899e8047008401183d1006a30a403f8d790f3e0bfc2c58a151d22399c6ef87c50a2626341e4821301420e54414838b15aa25fc54384fb0aa6133a050c5130f8a00d43cf8a151a022b642a880a10abe190447d8527024a0762050cad914ea39446398de919de2c9c13d8e710c0a32141a68ca906823b4c3cf8e15034a2bac1b98a530b362d7c48480a11cf639f4700891902e215c2092c3e10d51008e01a8c2900fe28fc519802514821b743cf82ff0b16285421287c50a260c042f381ff07b20f6c69281f10a8a15540e8802f196a19f40a8899f0a4e008a03fc0350f3e0bfc2c580790f0a1dd42898dad04262b5424683db02f22e3c1ec8124804725fc63e85d0804301fc6b58023185200843d281310b1619741f4402380fe008c17f8117030211fc11c83d907b62d4c20b83cd028f0ecc1d6839b040104c60118c29004238546398de900fe00b469c8df3032a0bfc7488e6715aa353c0c183db02f226ec1f784bf07da26341ec847f1da62b64728846d003e3214302829f00ca248c4948341025304a46bc8bed1c6a0dcc529859b16be24240a384d11cde16ac13c412980de045c5a9841710f60eb405dc23916d9008e0108c29004617ac56c80790bc9009e1ed83d915aa0f240bc806f091a045c1238b530472105c1e6887b16960eb41cd864f033a2f345b68205160a213c0f08223084e27cc4fd8c9704ee01d4547814b03f21bcc14d8026804701fc56a802107b20f6c26a84c480433854614807f005a13646398de91a7237cc0ca82ff0b163a44677842512ca0f44080898d164e210c7708d1d07923b4c6428c790c0a04c40a98341004202ec47d87c1025201e41ca88291af20e2c6a6815f18ce37bc688853f00462c1c52983430ece0c1c5af8110825300846398de9185201fc0168d39032a37cc6778b271a3a25941ec83db18f204c40a9834107923b4c1e88ee109b23a447338ad91ca204a46a681691af20532088ccbb022105360af8e3506e6294c3b3813d00d6043c0d38cbb16be24240a3814d07e105a65ad843f059610ac17f818116a611fc31182431ad104a67288c2900fe00b40808425004231cc6f48d39032a37cc6778b271a3a25941ec83db18f204c40a9834107923b4c21582ff1d22399c03784d502f212fc6bc847f17da38d41b98a530596166c6b48b5f1ab224240678824817700846398de9185201fc0168d39032a37cc6778b271a3a25941ec83db18f204c40a983410c0a32141e48ed307a23b8431284d90b163a447338ad51a9e123426a817907de12fc6f78d7915b239445f68b0701a609c471a829514a624247378767042d0086614807f02021094421898d07a20bfc2c58129072a0e2c4bf80bb02520e546bd8c2900fe00b422981010c4a0bfc56a802115aa0bfc094839507160eb41d98c2900fe00b422e84530856039c5ad82cb00522f341948b108043018403386f300420552094cc2900fe00b422b845d18e637a469c81951be633bc5938d1d12ca0f641ed8c790262054c1a08605190a0f2476983d11dc2189426c858b1d22399c56c8e510bd62b546a784d5097e37bc6bc8bed160e38d414a83731cde294c0a4876716be32ec0698081810227d477883b5074e160c03540d395aa0da41528dfb09c614242fa8835109d01fe614858b00fe1e9432e80d30cb60f12069cc2900fe19743d282ff0b1600d450a8795131a0f641ed83c90f8a2b54303818f091a01e4171861515b20a2c6f2407f98e637a4300827b1ce234046148e911cce33bc6d481cb0e862ef432d8e511af20f441e48ee11da6321426c8605069a32a418e81cf1a7205a41d5807f0286031c74882ff19de072c3a18bbd1ca230a432d8d7907923b4c1ec83db190a18143e281cf00fe050c6398de90c0209ec1a68e7119520c746808da902d20eac69c83d1131a340c1cd839115b20ec42c5848d02f211fc021810d1c4a207c14887370e721c9403a82df17fe0a1456f89e10fb2149c2a681fc818f353406383a519d60dcc5298767027a01ac08781a719762d7c484814712c60da409480d280871d0c2128cef1cce31cc20782c1087a05ac5728aff046a0e94675837314a6166c5af80431211050e6398de90c0209ec1a68e7119520c746808da902d20eac69c8e6715aa353c70d84bf074a33ac1b98a530b362d7c484814712c60da4069ce6f15660f2a03fcc731bd2180413d8cef05fe3214302834d1ce230a40e5865b1af232a418e81cf1a0236a40b483ab1a720f2426c8ed307a23b846818961177a394456c83b10e863a4473385eb01ce298422b801b95aa353c70d801b097e0e940a18ceb069e38b45298e6f0ece05245af8cbb034e0e2403585831de227d403f879105623804069854704bd073e1e48d0312c22ef456c865b0b161e7c6938e110aa2236453a8c6b1baa1f643fb8705039d072e17f8c290b1600d450a879f131a0f243e28513042609fc03c83950e42349c708838b15aa05ec36d8c6b12fe16042468615102613ec72c83c711020f043ec84930ada12740e7849709f2129438081cb095e280a13fcc29006a1e7c17f87c50b160f641ed8513042631cc6f4860104f6)))) (q (q (q (ReplayFast.packedGroup 6 0x28545cd861309be1ab200fc01b006a007c010c3d907b62e9a00fcad50036042411580351202007c21e82c116e6042417f842b0bae11fc1c88228803f26340018ad9129a00d42c6848d08b6114c53080e7017a1644014806d0a9a09dc58881bf14be07a406b84d3134e27843ec8acd0a4e081c56f84e300ee013c1fd401b95aa123400d802d129e091c56081ab01ba145a00dc00300422b5401183ef07b60f642468ba70b2e28542898a63003e006c2a280e505de01dc13340238c521eb42c68ad9129a29d4276831905e2174c3ec898d07ba08142938a1f13f227cc33986370dda080c3af83c280432b541158021005a2afa010cad50042000c4ba83ef04560424212858d1852011c6c6892716e60a8c2fd86f319a20e54203402195aa000c56c898d14ea15444a6822b021210942c68513142a008450a851312ea0f444c68a75084a163438c870f0f5e1e7c269874b0496304451285050a521f64223863702a219640d984770cfa04d425d802f03721922010c31905e2218c6ea803b088e11ec15584d30a4e3144580826302a1007e2cb80250671006e01286e080130b0c163897b0611000e0018d6b003e002432e800300362ef456c8d03073e0bfc1d88d070f8a174c1e4898d04b22b541f68475051617da00fc3c90c0a34046398cef1b52020401c801b07a23b840018cdd0bfa2ef472887431d22399c76984d9190a0d34654831d003e34e40a182a10756031c6398d01007233bc30282ff00060ec46818bbd00360024642834d010233742fe8ca9063a36a400f82a107563a443a18ed31ca2050c69c83910d2205e423f80430cd636b200fc3db07b2263476984250006002432d8bbd15b2340c1cf82ff0762341c2a8879f0f4e29d46ea864f0fb2111c0b88e011bee007c320855f0d26149c73287ff01860fca00fc00905fe000c1d88d07177a2b640b88e01004212ac681839f0f3e15446ea864f0fb22b743028cef0cb6006c66e85fd1ca23a447338ad5034a05e41f6848d172e06d40dc81b106e610b4529810d0cd6207c2cd829107fa01d45af82850dfa076c48484b10c861b1437684d08037000c32d84c5000600245de8ad9004235ac680865b152e2a745208a43147e28b45198d03073e33742fe82ff0762341c7488c7319de10941e88da91dc20f2422b87c51da63214302801b15b215440fb87a706020bdc2c8866b192e123a00dc2a100362644320801f15b20e7c3278a590cd2199c4118e6515c2053c3fb865515ea27540f185070392077200fc7691b59006e6398ad91ad6340401c8605190a0d340408ca9063a0eac69c84d91ca21d0c733801a8013000c66e8b7315ad000e17f80211d22399c6398de90006008c0048027005a1e942c583d11a723b846f984d9131a0f641ed83c91da6321430280651a3a007c10c87c100f235e419e8ca900fe20a422683951a9a0e2c491897f09f601ac03188fb051612cc50588e1094e2374534804080c7076415a824d092a12c453d89f913e60b3454780630ce61a02035ce5304e2294c3b3813d00d6043c0d38cbb16be242471a8bed1aca2cbc2b9872301d101fe3e082190f4a2b6414f807f056a09342588a7b13f227cc54786811aa219cc39a860a803f31cc6f48023004e00b469c8df307b20f6c642860500ca34741e48ed3131a065417f8003001238547488e6715aa353c41484bf02f20fb44918ad91ca224a423f846d053e0c7473c801f025101fe0ec8a1511f501e617f811703022d4c11c847f0706051c1c040278012008c17f8ad7022e060423f83d907b62d4c1c18381043e0e441d980ba8013008c0018021146628b451f807f153a2a5c2c584c507921e9403c83d115b20a7c14583d907b6009c17182b5001101fe0128021148628fc5168a330046000c17f8ad7022e06041ec83db07a20f24171810316a62b54149807b056a2b644c8828b09ca267c30f85868047000c010803500fe000c0108a2d147e02842c580230cba00d43d68a1505fe0f243ba807915b2144c314855109a6084c06040a1806a000c27b80250042290c51987ad142a0bfc56b85130b0e0f641ed83d116a60b8c6cc8293070609cc56c839f083a0c5a03fc0a100fe008a050c2ff15ae060412c8ad507da0f6c1ec81b503762d4c08d8482810302cc01cc20904f9008e01a865d0f5a0bfc2c5869315aa123450a85130f8a05e44c683c9042617dc5c7880d0516068c56c8187072a083444040039c2a008417f8e911cce31cc6f48cef084a2c9c13d802312ca0f440808ee1085630a40168d391a3a13640508d79067a32a401c83c904722d6c769843f190a31e430282a11a2202041aa8a530ece04f4035810f034e32ec5af89091c6a0d0c7288e530b5220a46a6800304de02b2040c82506ce033c6ac403980460084614802d131a0bfc2c584250202210c1e88a3316b62904229845d010235ec1ca838b12fe0eb40578395086610fc215862502020bfc1a88bcd00721bcc017815503aa019c1378028815f02bc56a408180460084614802d19de31cc2128c79014235e43028c850542115c22e845307923b4c1e8898d0202210c5198cb5145a29045ad8de9164e09ec69c8d1d19520cf426c82ff0b1610ac3128ee112ca38547488e6715b239440148aeb04ee0dcc16c8a530ece02043e08c670716368c1c8896103be038a040ce6701a6) (ReplayFast.packedGroup 6 0x144c4ba80611066019453a898d008a135a032cad9008e2b5c1dd806185fe01844c0807e80c301fc0238ad700c22b541ed80650b3e028441181f504a5028602380610aee2b52032c04715ae018456a807f006e1efc3698ad906ee2b0c134806507b501fe03f804715ae002c030826a81071d9c088406180c201fe1ce838301e50186030807587b60f6412940639bee32a468d825680c3011c56b800b142a018c0308a7507d616b43eb8075006e10946c6848d0f8a25d407c829d182e02d428989750f8a28540e98549143a34b46f2866b081e19f42c88a6480eb0184031848d008e2b5c005823e80c70184561832700c6312402383fd00ea2b0c03082af006e0ddc03f804715ae1f1413b8a75131a2d4454f8a990b4a0c7c1f582d3084a19ac3348e65081e02d415982b906a625c40fd83f7102a24b40b68bc90a06270c245807706ad01fe0238bf080c701d40238ad7091a1ed470b806280eb011c56b806100ea2dec1e4848d131a011c56b8d8b00ee25d428987c514ea285401b8ac306ee09dc18f8c6f16a234346be888480eb011c6094065884a011c56b8c410572103c3cf8d2513d5018e023842e80c32b6403083db12b1018603080471811018656c83ef0a5e011e536804700c2093c0848259012a08c410e8a150a2605441b64061849e011c55a82ff142a190408480950462087412c806500c22b6453a880100c501ae0bd877b032d018e56c839d156e173c2a8834b08aa191a030c24f0a26011c6d68a1502120254118821d073208f403083c7023e39641cb8063101a24ac2ad858b01f60944336406582120254118821d073a00dc212860906da2634577818511f635fa031c513047a334c488406190660f32023ca6d00c208c404a8109008e0e7401b8abd087606dc058858b009d01861278a15008e025437f865d181a169441e883b127e2122027c5fb124d011e56a809504a1010e2d280a6808319743e2844f07d61f6450f834508420dd201ccbe507720522011c00315b2008c455894d0b1a0604001852b007600e456c855100062ad44c6837c8047008c56c8a75030215440018b7312020f7c12e898d00e6162c43283790762020a011c513000625e450a8af9030204241158b73156a0f7c14c85cb131a307460d83d507d6008c47f8cb4807708ac08485da8073092c432402d8006144c0ae40238006205c56c8a7501d610942a8802312c237146d5837b12fe00bc50e832f0551008e001881715b229d407585510656363c51780ca80372b64001852708120de450e40098f3e2e12001c3c90012006c0bc8ad50006060456b859902f61e94074400980462b64176800900362cb40c48625084a0404379802f02aa12240d0819b0259008e00d818102f22b5c00483d1131a04042128ad500060c1401d40098006006c0c4818115ae16640bc8ad50f7e05ec7098425142a008c56c82ed07a226341ec86f31b76207c017812f001200d2011c18115ae05e40118ad4803700b4001858d00361094080898d07a200e44ba8041003600b46b5800307a2263401d8c2880832b641668c29092a1f044218c68807725d42c687c1098e086427a83630fae0a1c320859d142a144c6088db1196611dc51182d70bf2144453d87351bb61afc6da84ab12dd00e61e8898d0b1a2a044ba80a5050e31a462587c1019900b60168ad905da11cc00d8003131a0f443e6858d12ea28545a1857b18d100b600d80031852008e3eb82f280131f342c6897500121254634401b95aa123400d8023003200e456c83ef098a2b5456b802d15b20e5408084250c4a2b641768473166a01843f98c350de500e66398605190a01946f4801b1af2059413d818319522b5425f8d4f15ae008c0168d3912462fb41d5848d0032000c733894d00720e4c30d829f1ad638545f5803b07de394471a837307de39443ec8393000625342468ed31cce0bfc413898d160a0814400868f1c02147450288d51c5a39f40204039804635ac56a801b004600e41f78e5118e637a43028c8500ca09ec0c18d79195212fc6a78ad7005a34e44918bed19de31e44b285a9074a18940b283ab000616342468ed31cce0d0c14a80d306e601064848e6f0ec6048c2cd403b95ae16345508685052d00e63128ad7005a2b54073803908e6009e013802980522d6a01ccad714c22b54001894d01ce1894016848d05fe01bc5ad842b0596114c2c8802900da2c442718bcd075a368a013c32904de3a62011c01b15ae000c2c68ad50f8a202c00d8ad50006008c56c83ef08e60bb467b803509e62b541f7898705da0f4456b87c5000619fa011c42500362b5c3e280030b1a2b5424689750a2628546c6802307de009c17e8ad7000621d2013ca150a2625d44a684250f8a163401a853480472b5c0018d8d0a26377c4ba87c50b1a123467b8aa1006a105200dc01b003f2b5407e401b803600d40108ad5091a009c00f847507fd007e4c68003003e2b642c6894d0ba62b54246828b143e008c50a898d003e2b6414583db07b2000c2c689750a2609cc5a98594804f2634001801f15b216344a685d315aa1234530828b143e009c011c10b0045009e50a8ad5003e000c56c898d14c20a2c1e8848d0b1a25342e98a1f12ea1f5c2898023004e24941398697047610742768a3b15e9009e2c689750a26008c139865d0c75008e2c689750a26)) (q (ReplayFast.packedGroup 6 0x266c231849507f1017e56c8dc508c22c141fc8277092a38344fe40578fb200240c0800307a2103c0398d8f00ae28ac04140579b1e2f2c23a880f003b007423140558212002201ec009021200241ec83db16a63a54001892f05ea0e54045893912820154555883b000a00d449a838d07a226342398181068e0d2402b82a30c5a1bcc5ea803d00ce05cc03d8cc910e6263a02ac00900410136140810504b609146f3404b809a3482022c24f0009010608c803c80732b5c5508084804f107c02a402395b20e6406d400980120f4200dc00315aa2a2419987530b1602b44b8803906361f643f18193167100260048ad7000625e42ba85630a262a340568005023a1f646ef803500462b642128a1507b6006c1878bf30616103c0f7898d005e0af40ba8c1d024e0aa44b080268037008c4c680ad000604743ec85130b162b6468d8ad5142a205c24588270035008e056802280532b640018e9d1b1d008e0018d1b15aa05e4011813f057e263404180390089009e0018bc91b1e076438d88990745002656b858b0012000c1e4881712f2010c56a8179009629fc0738a61130e0adc013890b008200a42128101014a09dc22b83f9097a0b643ec86430a4e0982025cad70012010c56a858b00960bfc1f6898d08ea017a020c00301ce205c53f82b7130e0a7c3ec80a5183d009e00180e7102e29fc15b800502f20f2423980271aa6261c530800314fe162c3d2829f13820a2c0208acf0fb227fc4f989f903b209dc46b88df0226194c23740278c4a009a02fc5130035012e56b80090c72010e00189790b162a241f3828708ce086428787e3056a312c4348bc880830a7c0b340338006230453f8ad9094215940368033120d00260048ad715b20bd41ca80410012261c0018a7f15ae2b6401182f5072a2b540bc8b5b08ae285c25e8c1f1b322f6c32189e10a4e1a8c0eb40418f82261c56c802308e6000c5ed84670276131c287887d0c3a009429d8003102e29fc56c81d307c6158c48380f700670d8431840238b1e166474a40098012000c68d400995b218e2002c0050012162c0118ad6800b00242c780051af500260048ad7004600140048ad7064200b674a804a80130f440048ad914ea144c4c6801b942a000c60e801b015a313c4bc87d91216127c1e9401b800625e403f400980060bd41ca8bdb180a02b43ec800315f2205c13240058b1a001450a8003070a25b440b801b021200b400d800500060024021402d844230141258ad30b3a219441d856301d9006e002800315ae010c56b819e801303f40168ad4800b30a42c58009004610941e8800915b229d41f585510f3e001400180ad171a38444c68e6509963074485801a80132ef40048599007100260028009004616640bb8e1118d5002621285990f3e001400183d1001200cc00184251a4a103c4c680731cca0f440018971171216640568b6f01061a6448283d4806716643cf80051a9600cc5b981090456086c36e83ee80132b5432b83330c822a243ca86d30f7e0024337898d1cca20543954033800a16645c640059852162c0198041008a2b643cf854b084a29d41f58ad9013e001404e80030be6006c6e784ca808b000c22f4041814e00cc002809f000602741648ad516f61e7c02088ab05ce152c2bf890f154210941e4807107d6110c13b87f7054e074c19181ef0c9101060018033000a027c04e82c915aa2c0a01cc003081900ce032802315ae02b41e8842500060284019898d1cca3072019c0651ad6008c6bc86011a022b6456b80a10abe095c65489150006029c748808101d6380466d83d100c63b842ef8e51190a058c18082eb172e017c1e48d7918e618046808ad70abe095c6548b970c0a353c48a8003006602ac7698a53008a2d7c01c80ef0b8a26340208cee815b000c0c840a180ca029c1d880a0814f2b6453a800301d6008c56b879f07a215442128b7b129a22ac18c8a2915322a7c19281991baa26d426e84a3121a18dc16a86bf05a61bb43ae8249141a0df44cc87b680cb01945de40718aa21e7c4a68dd514ea000c0b889730cc101961e880030b1a2be405783c900ca1634001897115322a7c3e2850310ca0f442128d250f0a1de44c68e65081e22842f3807316de20540ec80830d321fc453c852d11ce127447b80ad151d0196001858d0f8a219457c8aa112e20f44212817900ca2dcc3bf852b0fea26345b78c1d180e190c0ec808304221254271847d00e2119428a852c80cb000c1e882bf0b1a35ac00183fd0db6263403283eb0f8a219454f8a9907a207640418a79014e24fc17c406580062a841e483eb0b1a25c454c8a9f0f8a140c43283d100ca1dfc29588a1131a307424e81d901061fc424a84b503a501960018af902f22a841e4858d12e22a6454f87c50a0621941fe898d093a02c431381d90fe201945fc40b180062be41e489ab08ea16fa057cad7031e14ac01d898d183a092c4328083092a28cc02b40ad894a1e2a053c7c50006373c2868a8f03660dd2050cad914ea000c0ec837912161ffc18788be805b000c4b8802c81072c7c001407f800602741c740459da627bc041400b8792011456a804715ae002c320807f15b229d4030826c80ff011c0228ad700162b5410782ed07b20f6c7014045808a01d2032c7c50b42143448289031946055a022c3c9008e2b5c3e285a501f2) (ReplayFast.packedGroup 6 0x225a00fc009008a08dc0e08b29001a06fa00ac2ff001201a41cc8015003e11e4016401f8012007c0ac800515aa08dc046806f004200a40178433004e0ea2017c101081d007e00a82ff00120e64022800515aa01a400f816f08e500b61ae86308053056411b841b0de2009e3cc8bcd016d00861cc83ad06b202e416d8214803f0bfc0028009002a01a41cc801f15aa0114594823700d20d7c06781bd08e5007e3188472802b001456a804500de005468f808d00120e640348c1902f210940f3832716210076172801a802b0024007cd1f00a1001617f804505060024011827715b20e6400186e9007200140348121100a11cc69880530036109c00e8031046e040409b84cd0f82081c00a87d913be156c22e83d9118e2c44007866c803b0a0c56c8045001201a41cc812108e608dc1af808708b9001611b810101aa107c00283310269006e11b81010e1206ba00ac2ff0012024c02080ff0a2a25d42d28003002a2aa42e180a2802b0024022823715aa05e42468019002a073402880f1000d005656c83990741004e049802b046e01a403e401187b2326a006c543000d00260018008800f00dc0288061046e109408081390fe60f940bc400584aa2b62001c003012a10ec00680050a12026c04480030a52162c6874005800a000c04a82f5138e25fc5e380690732343c2c5800d045a1674027807716d205fc01586f2800b001c17f800500062b646e88047045a060408480111a1e162c04a800d131a0f641ed8015000e0bfc56c80030302025423a8a6108c6004c320885e80270f444c68d0f0b16003400989df0fb2149c5868d50802b371400e81d100ba016403b801b03b208446ca84d3002a109c06b80310266071c0258820803717cc07a801b07f5007656c8d0f153600ac28a801503b238bc07a801b92fe24cc64940159b2a134c213860e800f0bfc002800315b237440c083d113c218dc4c683d907b6001c23a8a6108c6004e24a8476800f18dc4f08003008e08b40c0810900220254224800d000e269c21380d7090e183c0998107015205140e88059031a01dc56a841100d636b2008c027015211c2002c003012a0014006c24b0f8a136a002c003000a343c2c58013001a005400885bb182100560068003007a287c0ec86370a5606a2009cab70005004656c894d05fe1f640c080ab002214640c5816108ea298400e401187a224e445b88b309c2074c3f1863d0559003e0f682bb15a900362f9800305fe0034001809508750036556858d1a1500160018047030208b404a82f506760e640e180d7070e144c002800315722854289809505ea0e641c383d1131a203447d8cb518de0f1c4408ad504ea061c6628a2b0345001600285050b1a23c2002c7d9143e076431b85b28007000c0028ad900ae00344c68181027e00ec1e8852b0496307404180ad10ca163c12e400d8be6157460283110b1e3a52002c00d000a00d45b98a5507b62634001800d000a00d400780731201003e4c6801b000600fc002800d006a0f4412e852b015a003c1bc87d903b2020c5ce87ff092a2a2431e8ad5002222c452f82ff104d00462c581d31a9207bc6e785b7061616f44138568801f0efc1d8832c801b003c0068021002a004c03c400d801e0c3404b8013001a008408b81810022045c0c0858d001e025c001898d07a2007c4bc8a8900f60ad4105817d133d004656c8473072a08cc146828f0f7a08e4026400f8de60084014800f002201e2014c2ff000600b408b8181004226341e883d907b61bcc5a9802f005211cc1ca828d068e0e32014c1170b1a14e42768003115625340148003102e060401083c9022e0c4c12685ab15aa08e42138c9710f6018c21f822f044e017a014c0330052010c56a4033800622ac4a685390ad613b456a817d179500b6010818115b20bd42398395051a1bcc04c838d068e000a010c01b0006261c010802d118a00fc5648ad904ee0e5417d402d80420054009802d09aa2b52016c021012e07c400a8013000629fc08b81810ace01ec0198021012e060408b807b005900ce1e781d30c7e1354162402d8006143c5cf402180422b640738003003e159c53f81170302205c4bc8907005a0de452882d1050d00b60018a7f130e0152010c003003e159c53f8117130e060417a8473072a01940108025102e25e4143802d00b6230448383d106c20c4c1bc8033066a074c0f9861d16a601ec26340658b1e163474a40578982000a02ac3d1056900f6084865d1761006e17f801a805f02641158a47005e11240a08664803700f400d837f06e20dac167800900aa0ea448040558012001401a843d120100f602a8005007a106402a8431081d00f611c803480370154004800500ae00f401a8067003601941138b6d17660a22032c181044a09045d9828900c9006e0018ad5151200f43a98067000a00d402b8055001206041e8801b176602fc2958a2080370e0c1c6801b075e2db4241406780122dca032cae50e1a2f6201ec05700aa00f456c800907b20f6c5a980fd15aa01941138b6d17661c5202bc055007a2b6402b8ad500ca08ac0044065801206041e883d907b62d4c021848280af00142358055007a2b640048181000607ac0328a61130e22bc1ec83db16a637141fa80fd006a08ac24181c5015a035c2308c2100ad0196004818108d61204231406388ea))) (q (q (ReplayFast.packedGroup 4 0x600480071ba2001417f823702020044000824b0f822b540378179091a26341ec86f308fe0364413801910ae00ac02081d50e2a01440ad8425027219f44fd885280030bfc002800f08fe004400485a5046e04044ba8013000e1f5c00a80090dca1bbc11b8101001a000200ac0150012145407f86f2802b39140f786f280272b54037848d07da0f643798857005603fc38a851502b6207442781e5035a1bc409c401188463202007c0090b4a001c11b810102f22b5437981ef0056024c07f851512ea1f5c5548e450dca2af40d0807c801b035c55e400795b200240348005073204841ad82ff08e634c401185a5001a033c0ea800708fa0cfc00480451bb2271c1348856801b2b641f78ad500120e640068009008a2b642398069066e0e64090833f138e024c008400d88fa03fc009851512ea2aa2003c09300810016022800515aa00240bc8007019e146c00640079542001456a8009002a2b6400d847502f2123400c8dd1130e2e442d280070012005456c800e800f075400e8d1f000e214c34686770d0a032451a401d8fe608dc080801c8037005456c800515aa00245c889871ba229841e4801f01ae033c4298179001e169456c8a61130e269c4ee8425116a2b542468045046e012400c820702b21f6400d80f50cee27e44a38d5307ae) (ReplayFast.packedGroup 2 0x166c580e1127224f4499800100121f14002812b000a00043e28d8b01c224ec49e83030012000c0058434800b00043e284130012362c0708315001605ec1b780091b1601dc18181ef07b20f6c379885700b1000617f8009046e000402e808f0122016456a80770f820e7401b861680030f6c000839d0011)) (q (ReplayFast.packedGroup 1 0x452000c0091a1e000c00080070a2625d43e285a501f2002400280d08007001c4ba80010f8a169407c8c110012000c5508a15004a0312003c00900e9) (ReplayFast.packedGroup 0 0xc0010012))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x4a00000800000008000a000000004080804088024000020200040000000, 0x4a00000800000008000a000000004080808088024000020200040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4a00000800000008000a000000004080804088024000020200040000000, 0x4a00000800000008000a000000004080808088024000020200040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004080804088024000020200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4a00000800000008000a000000004080804088024000020200040000000 (by simp)
  refine peel_all [30, 45, 53, 74, 77, 87, 91, 98, 107, 115, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004080804088024000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004080808088024000020200040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4a00000800000008000a000000004080808088024000020200040000000 (by simp)
  refine peel_all [30, 45, 53, 74, 77, 87, 91, 99, 107, 115, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004080808088024000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5582f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2944a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba15429845) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa25449815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19631c61883)) (.fork (leaf 0xf21a432829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c698cb)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10f195) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ba36c668cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c434851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1101d9)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b435863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca29451825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1121df)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35469855)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1722c454889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x10a17b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x73066)) (.fork (leaf 0x1da2b45582d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10615d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc31853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10d1df)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21c434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43b839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11718f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1f61ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10aa13) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d44a835) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6589b)) (.fork (leaf 0x15626c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1a432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31833) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e23c4580f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10315d) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e434839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc78881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11318f) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394668c5)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114a27)) (.fork (leaf 0x17a2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec578ab)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1141df)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b634c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3544a855)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x79072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba344668c5)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c871) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212422809) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1101df)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45282d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439853) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1941a825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1131c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622a452889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154e1048d368aa3082469a4447888e34ba2a7c4471a59152e2238d2a8a93111c6944547888e349a224c4491a2115162248d0e8a831124686453f8892342a29ac4491a1114ce0058d008a6312c4654452f8962329a296c4b1194914962588ca28a3f119c64344a1894231da288c4a118e912962528c68896f1294633445998b212dc22c8c4a8a0712dc62344ff963621f2276cb1b0b4d05d658c817489af2c7c05283b10201135624a82c705e1131e4348a2f112d131605883ac89870f142ef88dd0ba512d60828b1e895338cc1648e34891b38540008e1688df1f7c3f087e30fca0f0446188c71665117658f81010086041a225c08500f9112668283c71a0d111e69186f71a4911066898b6d1a29082669883ef1a6503d66788cef16ca3312078ccd901e2336a005c00b19d6336466d8209001612ac2588ceb01ea32646548cbb001612c42338ceb01ea33b46688cd3198a32dc65384c3192d08266568b63195d03d666d8cd9191e2d6c648400b898a03d42588cab095632742548c8d094231f410484470892112c22e844100163f3c7e68c0c8017002c60d4441888230a222ec46f1865112e22e8c408893112c6284447888e3182104c48d18dd03d625884ab08ce12842528cbf198232b46578ca91932326c6478c91191231dc63480f508b211246248c4b188a30e41048c3681eb31646298c5501ea12d2262c4b10956119c66a8cd7198a12f465d8ca91936130e6438c7f16a6320225eccc5195a2d8465744b7896e30d41e18c36896f112461c44b58cf22c7a258cc9f07ca3282255c4670952322a233c4ab0962119c22c844918b6317462a8c491896311461c81f9186d12c62528c6a8957128463c44a9895212942468c6c8953128463d44a598c6000c63244a198e20f14639448d888e119c62f44478896111c627444b88ba112c61f445d88de1174618446f88de12347e68fcb181512360058c1888df11046134467888e116462644478896111c61e444b88ba112c617445d88ba119c7e58fc91811119e0058c1688bb11046124459888e112461d44478896111c616444b889611647e48fc7180d11660058c14889711046114449888e30ac224844b1f8a3f0c601444b80163042224c441183d111e22384491f8e3f1460244498016304a223cc2108832c6460e400b962a303a004c009175a002a211c0091756002a210c0091752002a202c009174e002a1f8c009173a002a003c009170e002a002c0051686001a1f7c0051682001a1f2c005167e001a001c005167a001a000c0011676000a1e3c0011672000a1e2c001166e000a1e1c001166a000a1e0cb1b162e2cba1dfcb19162a2cb21decb1716362caa1d6cb1516322ca21c8c00b162600221b2c00b161e00221afcb0500150d2e56e800a86932994005433b94c6002a19cca6100150cd652e800a865f270c005432b937e002a192c893000d0c8e4478006863f223400342e99112001a16ec887000d0b6e442800685b3220c00342d790ae000a16ac85500050b4e429800285a3214400142cf909e000a166c84d00050b2e424800a856b1c2400342b38e0a001a156c6fd000d0aae37d8006853b1b2c001429b8c3e001a14cc619000d0a5e30b8006852b184c00342918c22001a147c60f000d0a362e680028517172400142898b8e000a13fc5c5000509ae2e0800684c716f400342618b76001a120c5b9000d08de2da8006845f16cc003422b8b62001a113c5af000d08562bf8002842715f400142118af6000a107c577000508262b9800283f315c400141f7800e15bc00241d7800e15b400241d3800e15a400241d1800e159c00241bb800e159400241b98006158c00041b58006158400041b38006157c00041af8006157400041a78006156c000419b8006156400041938012155c00541918aa600220c7c551001106362a780088317152c00441898a9200220c3c547001106162998008830714c400441818a5e00220bfc52d001105de254800882e70f140044165878600220a8c3c10011050e1df800882830b74002413f85b6001209ec2d9000904ee16b800482730b54002413785a6001209ac2d1000904ce1678004824b0b34002412385960012090c29d0001047e14d8000823b0a64000411b852e000207dc295000103e6148800881e70a3c00440ef851a002206cc28b0011034e0c98004819f064400240cb831e0012064c18d000902fe0c58004817b062400240bb830e001205cc185000902de0c18004816b060400240b382860002058c141000102be09f8000815b04f400040ab82760002054c1390001024e09b8000810302fc002407b817a001203cc0bb000901de05c800480eb02dc0024073816a0012038c0b3000901be058800480db02bc002406b815a0012034c07b0001019603c800080c701dc000406180e6000202fc07100010176036800080b70194002405980c6001202bc0610009015602f800480a70174002405180b60012027c0590009012602b800480870154002402f80a60012016c02f000100ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c166568643195d14b62968cd90e621c1439784a5199632c429286bd0d86144425b86d30a06310c5a38c448e6314b466c8705198a3324252872f995a031c657461f9dae187c76c472d900e2f6c405472785be0b841d64725964e2b1c3ca86ac8e4725fc5f889848cdb11ec23c8af30cd91c866b8876b1ae51c7e1eb83ac820f041c58f470985e20bd415d8059077d1b4e3698c568a5b14b467144fb89f63e52383c4fb1f251c162968ce48d871b0c64146bd8d7a324a381c21d16de0882380cdbf0fce370237fced7128e3b621dbc839076e1a2408146fd916e00e237dc2e313011be63bc81f3078200141df46e39bf620e46fc46e19b9a36fc5c28dc08db7256459946d981c22d7c06f46d5906a2012354c001061e1ad2345c641100919b6171897e8bab0b1c217458382e210b2299caa1153a2cca297c943127e2cca23fc49d033211fa28fc58b116112f6302868a8963175459344ab8dea1d52233c15d0cc50e561ca8947164110a62148b248893128c35444478786160a220c4350b4d082646e88d90779042e58f84b516b2042a078c37b06ee2cc2076ce85061a3a1a066c98317ea25fa005c4410daa082422384a11a421124297851f0016119c25584b11a0233bc6818cad097a03b46568cef18fe0332076cc87193603c46578cad19e233bc6478c9101da19b458f40f19952325c6538cbd19a203c4673451f8a3e32dc29980f5199914be29980f50a5e3344674800b1a051b560d08d4a888335746ad86d50882353236ac4a11a3a153c2ac854583423522250c5450daa14b467484a10a5e334a36accff0a5a338c66c8cdb19fa33c45b38cee8a5b12846678ccd097a129622c8cb28943116428f8cb888b314b436a86d90942129436984588db31b0c64246d58d7a3252369c6d3163e31542d28c528da7314c0268c548d9b381c0038e088d9739040028e428d93393c1718e508d8f3c141d98f068b873d942448f6689f7170c7c884fb1f1d170e2e18b268d8b3ec42118fb28a633ee40048fba8a5f147c65e85310d7a12ac64c451f8a5e1b14361851e8d8b1af464b46c398fe024464041a19a7e06846a046c18796160235fc6f510621f6212fcdbf04be370235ecc8f014e324235dc6f5106216522d8cb27152a2a5c47685b08d730f941df46b787aa0a9420b46b585820b7c14f444d9e9611347a646b396421ac45fb89128d63242c59046af9dae3b64304896116411ab65938a8d17ee2a52271c4e3164d04ce1b4813306dd1aa616384248d4f0ec4351c04705e10a3e58f868d051e1a6634c83c083fb07ec0fe83ac8d4309140aa82208d1f07f403e4687890e0f542064683886e10e41df467f87da0fac1d6467d8906122c598467b87660bea33cc8c111960f0233bcb2110da264446d8aa30ce519d6590891117da244a147cb1f0d1a0a3c3454673921a2c82338c4f707a613a2337c247077d19ae7a58a331e9919a64ae89630781199e4c38bcb131119964ae895912c60f043b98b328cc7086c5a7821e8cc3055c2d3465f85c611e232bc47b172211d232ac43902ae104a328cb25057e10dc2178b710851173618885cc8c9f02dc1df459391de164a29ec8210a79192e3c987910c6b22641de463191da18c2166c2cd0c6322644c0462d8c5a23bc4c045c39f1e3e442e18aab164118a63f787e91665188e37a8b248c4320cc3ca880a8c3f254c4a683c08c3b35dc6c6424b9b7e092c6e0461b90c2244a084c109163d1866387880e8c2f0f7c24a84728c2b2454590461387a6166a2ebc3cd0bad0b3616682d51161184641e85ff0f3616e22d9cabb0b65183e2298b308c1b1b54367447788e62e8423b44059ef210147bd460b87a6139a304ced706fe3b62303cf4b1e9a28e451d83c08bf709f408545f782162c7a2f9c3c110ce2452270c31109c1041658f8b570209029e0538607163d17c67548ebe8bdf3c441f88f128bcb3e6c2f245ed87be13722f5c49d05e914f629e86250e1e165a210c4211f4917962108fa2868b0d1459045e3945a28ac59945db95822ae459945d789ee139a2eac4e717021372191c323064a22ba16cc2d905b622ba2e8c7e10fb5173e5928a21180228922e6c4f709c1172e27e81ff09c516de3c486ce894f2b442db417d894e05f22e4c63315de26121a2c34317120d122e3c7650ed22cca2e2cf4b08763d322e1cf8f0a123e42210cf9f08423e822e0c83d0b7116fe24a8b248b7b1e7c3ce83bc8b7715d454645b9958e16de37a87d08b6b20245f3880e8b672b0c59945b18f361e641de423b8dee08ec2c645af8fb62f943e945ab94a60f4c23a45a98eaa2f5c3ab45a788222e24209459b964e07fc2cd45718ae22c822cdc4f909c916662158b8f0859165e41a88088b2b1e5456387d08b2723b41de459185f22e3417a458f8f2a2c9a29bc4210a6d16363ca857e8b0f13845934581881a10540648437077d15fe56487d08afb05c4212457b95522a3a2bcc37d06f20efa2bbcb27152a2fec548457593a627541de4573879a13a22b7c9410add15c618f89110adf25141e0456d8de22754367456b821e04441df456989ba159e18e831b07590c7e590890d063e24422b2c319062e0eb21ddc3bb11a226122b1cfc11fa112362468e208ac3123470f455f891a38722aec48d1c35156e2468e188413082469e4559841234ea2abc2091a71) (ReplayFast.packedGroup 6 0x2c92454cb211152228404583448baf175c59348c182ae071245dcb2709fa080c27145cb8b962c9a26ecb270a421374456c207040a0eb2455c2a5053d22a60ee81e10af109de13b880a914f05ac1f843e787d20f9c1d648a5837a2dd40df48a3838e22860ee81e1077d227e136814d037d227631c8690873f0e7c4d18b20912f023c5904895939e27441de489385a20b5c3a6489196422644339488f8e1e206440648498e36191c402484384ba085a289cb25086a144c217484181d22d44071483f964a149c0b784248abf3c8477e855e905f3b6c77648299d663b32413ceb31d8d1fe67458ea08fef398473a46cd9cc239ea364c6cd0d911fbe6e28dd88fdb37146ef47e98aa236ba37ccd9b1b5d1b8e6cd8db485d70bac6c641a1834235a236bcd511ad11b2e0d08d628ab735446b1454b8a96210476e454b8a4a20fc76445258a4a20bc75a45258952209c75144a989521b8c74644a989521b2c73b44a9895214942a5855b1c5512a62548e628a4b1b5c29287f91be11b5e36987f71bb51b4e36287ef1b8d1b162a887ed1b6115462a887e91b39154617586d31b1d0bae2a385511af1019e00d801d00062c7c2b5804102120bac03345478342151c6b2444b878a004c2b2844a834313ec0d08d528b870ecc4d945b78ee207ac37c45ad8e3620d431e88048a871c644e583c70de21b5c2db423b814e20e411d44239052108c4cf8a51156a2bf229ac8430b5914ae57a88ce82f714ac0bd42878a860a1a0bcc54302f1116622c88488a07116466f85030d8a33da27dc4590a6a170c6704405880a13ea422c40510891b1e3638844911b3d247ac488b9e8e3d62444cf491ead221e7a38f56910b3c9c79c48839e4e3cda43fcef50d7921f67698ee890e33b54773486b9da63b9a42fcea91d81216e7408e9690b33a0c74c48578aba39b2246cde5091921566f3848c90a736f46e848519b763742427cdbd1ba521366ca8da68017002c6c2484b8016360a424ccdf0a6911664248459196921266588cca8a633ea429845599f4e14c22a7cfa91f5915167d38fac894312846b64511894235aa005c4a1001635ba252c5111aa9128642485450ab2153c25284a11a3d21262888d58908f14446ab45319f5614c2210cf9d084113ee7c684fa908b3e2c27d47079f0e1c1a202cf6308091b1e7b084048d873d7c36146bd9e061af22b0cf010ac117be77f85ef0d8e3c2a2f7c5ef1e2d2106762883f9d6220be74f88279d121b8e73986cb8952397a2aece310ab9155e71785568aa738b42a946c99c52152a254c55b0d921b2c71384a91c6d1b2e3658e448d931b24729448d9bee12322a4cdf50a9114fe6f9853e8d9b37bc292455b8ff2156c3668ded0dc637f2366c6cd1c151fe66eb87f79b861fbe6d687ed9b321fa66c586d39aea15466b085478342353a29accf50a05068636281a10aa2151c68b8cf30a6906860d08d428d8b33742e1ccb1198d12de62284b68ac7310c25b45318ac614c43628fb68a6314c47df45638ac6170c3628fb48b8714c47de4405880a3ddc2e18f6c880b10147c046c38d863dd42e18f6a8d8710147bf46bd8d7a1b1c78746bd8bde3c6a2b0c5610d8e3c322b0c5ef1e31157e2af86c71e11157e2f78f148abb15742af84a91c7d157e3658e4c8abb1b2472d45578aae15742548e3c8abb1b2c72545578d9239622a9c5530aae12a471d45578d9639222a9c6c91cad152e2a58553095238e22a9c6cb1c8d152e3648e54891b12342a586e31c09152e3668e128a9315842a486e31c0515263668e108a7f157c29f86e31c0114fe3668e0e8a4b157429286e31bfd14963668e0c8a2314442ab84a51a36152a288c1a11a8d140e28185530a9214fc68c45038342351225bc5250d7a1b0c28884b70a061b4a3e7cf6f093e3dc23c7c9d10dae1e3c149466592c219922b4cb270a3615a236dcb270a4215a2347c3c5013e1a3a0a2c3c7034605ac0a245d99dae3b6435786da8ba70f142ec85d28bc30f142f085d280fb0f14041807c8f9b20d434547cb964a146c2ea46b580021ad23e4c3c707a2053c0a247c5878a030c04f807c8f772bbc345460b964e13dc30545cd8b9a2c9a306c3c70c19198621c8660850b20e414244c7800a131a3dccb27154a273c547456d878e15b23dbc77103d633c467786a50df204aa3d8c36f171e0dc23d7c6450f16130a3d0c06d00f60db23b5c37316b20db23b4c981179226223b2c1c116d2070a082c105021103061f280c089cb139459344dd89ba2c9a273c4e7164d10962128b24867f0cfc59047618002216a3adca2116491d4e5148b248ea3288c592474f800a225a3a6ca1f16491d165138b248a9b108c2a6474392262c823a0c90f164105d637b8174853f000414f473f92222c821f8c3c702890cf619e8b2086830d04590434386862c821a3c34716410f261f883c88e170fbc385473b878a01f2018c3c30061109e2138b24885f10bc592442d885a2c92215c42b16491b3e001806685270f1c3674007800e0a4a39cc42315f91cd654a8b26801300245834733951a2c9a398ca97164d1cbe5498b268d272a3c593410382062c7a080c101163d137e26f8b268d230f142e9468d8d262c7a2aac691163d15063468b1e8a5b00242aa443d887a110c59844a58a8214b467c8cfb19e233bc07a8117163e336466f8cc9094a))) (q (q (ReplayFast.packedGroup 6 0x190e0ab8439082d01b625a806d020118ee323859288bb2b5c22e8133077d031e0638643163d180631d8600888715ac2218ac095b32b1c3994ad7963e043c04d810695ab35c46b981eb03e60efa34cc3b1014a0da234bc6970d3115560df80bd0381150658f8541177a1552567c219017e0872560c113022a2cc255fc141077d249641a8924957301e403982168b772c9c56385ba91772c9c55c83ed117619fa55ccb2709fa139427382010ac922ee2b288ba956b03d427d811719b10cf65908ab506792996590808f14ca141c55acb93067d2abe27e833e955726741d989888b2f19042cb4a4187de0f024cfc0ab0849257e44a88f88d9718cc577872c85d726846af84b7198a1b2c30e8a2d05d51f3e3e7895e90ff267c43f455f9482267c2af45ef933e17ba423c9a1108d1b264ad86c88aa7256c2a946d3934212dc3698dde8aaf256c2ab485792b6215a288c9a10a2112964d084a4834312dc4d081a0894326842504525896e256c4d085251d8d1fa64d084b70fd11b164d084b70d8912a625b89a112b612a47504aa7896e26843654aa1896e26843698dd8953f268425b82ea8a8f268425b854689f7268425b84fa81eb268425b80f48aa3268425b85511b692136005884c8d8f1f3c36344058f9e1012422c7cf10891b0e3e786c2910b290444248839482220a2b0c99f0ac11af64cf8ef70d792a765208f229537290479242a990de0aa45904a97822200dc0744a9582de0fc2549c3bf0d060a9c2074a91837e014c0e248e196420ef447088610ce50a3e58f81d30b3e0a3a547c3b3135e0b1c1b44a8d963e0ec408384b50142011c1d64a858f221e4c4188b250dea224c1de890d042212aa073c0e7168a0392541c74117d21cfa470c8e111c60ef2540c38b14e704e41df4a6d893a069423945e9932a17a2533cdbf04ba37021c5c38307162cc2532cb21011e141c19e4a63964e1e54564873294c32b1c37a87d88d3f33c434f8cee8a072c8475786090a05297e3ca862110662f644024a5d906a1d7a52dc08f012219ca529c89b14a326444c040e381c62d3c0734a4f8112091c11049ef8a0e27ba523ce791cba3992522c7cf1e8a27c444688450d8628fe21087070bca28fa521c7d317ba1f42425c8330f261162005c9a11096002c0f28d5e801714440054a419e3a0f6478f49a19a26057468a495b92b626845904a3f9f5e14c24a8c951164128f631d85ff0d2118fe31f85a1120928b63908d4c94572c941638a29892a1092513c035090e28960ad81be807b00f401980308893112459245d7964e146c2eb4a2387360e7459848c183ba2302510c99d0ed124564f08915077d287e053860506d928661d989af06e5284631f85a1088d283e15f83790ed5282e43a8760822f33c408b8cee85d30ba43a24a098c7618fc1de4a07808e1a72502cac915aa139a34ec03500611a6e34d869d166517a62f4867294030a94161829e873305041cc83be85570aac3ab49ff812e259a174c2e90e9927f6243847493f7033c1df497592ea22e2181c303077d27de04287c493eb120459849f38ec60f024f8cf531eaa171479d8f4090bb21743b049ef811e26ea2cccb2502ce10e42cc45639b7e1fc46e045039d6e3b2c76f44598bfe1f4207ac45901ea140a25bc563007212da3bece651cf103866b8877d1ae5014607280e10f4201441df49ed81ca014407049e19642022c1be834483cb35c40f28d7293bf3b5c1c78ed892370efc45080371235277629382c706d22e6c1ba49db964a10a45c6842c93a33cbc7a049cf81121a0a157cb2110de2c5415749cd8112094c381422f89561bd411749c59ae21de46b949c39b2e367a4e0c6e90eba0acc3ed49bf85920dca4dec6e90fb20acc3ae49bb82b608624dcc111163d26de6df87f51b8119a676b86691db126ce14d82970e7d269e0ad84128533185414c8672934b026406049a39ae21dc46b949a19c460aa4712499f9df20e7c77d495b9c4621bc7124435886a256a4c5c11b07591b463688292845f08bc3ae497d814e0da23f2c7df0fc925d65d988b682631f84495412b99e233bc0958131077d25b614983bc8fcb1f94599496b9d9e3b8a4b4c26b046e1d7a4b3c07f0e75259624a847c92c33d0c7a94395872a0efa4afc6c70d86108438385450bca15624adc4331661255e3f183c0916b367c6d948b391662fa445a49558b160ef24a9c7e30bfa1f5a2c2c585088d0ad637487e10fb10ab615a82ad0fb117ce3468bbf0a8109864588261117115c659085710ade179c2f949518ade0f044338742929f121c32b494d89fa137a4a5c48708fd2526590886d156e19ca300c6010d21250637a860515a21f42490c821124124f659085e711f924be40c8618925b0ef4486844692571bb43ec4925903224863878810919713dc465491b83822dac0e3491596420a9c1bc834692272c9c29084b092231c74402490f900a2f6440545898b12111a486c71b0e320ef2485c71d08e924260ce83ac920f1c5438983bc920b162c22343cf87a20f3c1d64903829a05b41f849019642177c55b88fc91ff1c4c30648fd964221b444845d18dda174247dc9c913960ef247cc8630ec123de2fc87e311eb1f6c5ea87d68a13142427b872e91e728bc51883c091e32a9434948cf89fa232e2848692918f11d45bc847c8e3f0f5438f48c3958e) (ReplayFast.packedGroup 6 0x24741b74aff95fe2cbc5748b2a95ff0f1c3968b0f011e0244590899114a62382574c08f0122224243dc10116be040a439c99d13220d0a1abc64706ad10a65798ae085a319143d785e116110a1601784c109a20a143208b1f10e60a1432383c70c8a0ef426884c1099a12cc0178b2f0c76134c3208b1f05a210a444c876090e71dac58682c7014e029435d8b24885316fc43c887310f61bdc04980ab164a10a45648a95092a20c457f858d0f2a04ec2fe87d9077e000c1e087e10fe2198a168c4d1098200bc1e382850c76190458f86470c8a0ef426684b3165e134c59d8ae9167a2d1c16885bf10f21bdc0558b25152a20c42c689331322199a5a3c4d1096600bc1e382850c76191c32283bd165e22643b04b4395922a6259ecb3711321d82574c3c7077a024c2df88990ec11d4e24f8495164a2b143a945bf966e2ba443c85be966f0b243b54b2f8c8e0f1c32283bd0552218459d4b0d86de2e2c1b64285829e2cf459b8b2f078e2c342c9802f15e612cc26684c109a613445a18af305092d0e0ce83f110de1e3454c8ac906e6048c396826f090e2d060e28a910c9d21be595808f01222c844378890967b2cdc5978b0d005e2bcc25984c109a613440a68b3c967f0aec1df4b3d96760f1c2c989910c6216f41de8a9915920dbc39680a704de17843d7821896772c841a38b5106812cde1e38b0d0b262bcc1d98722965f00bc25984cd09a6134453a8b3b15e62cbc5548aa302a6198c59b8af31062243a59bc19d090e09b41f88413152202e459b4b3b89a612cc26884cd15e600bc53a8b2f1546054c243840c966f04ec1df4b2f96422cbc5a8834116562a941538b1316352cbe590808f068526fe43c89be96370674243814f0b4e0fc405d83bf152209bc3964b0d95e61e545784357835e066c1ab4b0b90661f42581c831109117ae02585ea8c3726744c0414985920b1c029cb250ea62f4c3a8402f8f2a05340a4802f00a62c8446d83c715e612cc26684d314a60ef430d8831121d173e05383b3093e12542e782c912660da230dcb2111b606741f8845d0cc602e4595826d0c36024455188fc88bb2c844c888db15521172539c0410209186e2438a9114e6103222ec9010bbe19cc243886f0819106e17a82f9093e0b243a643579032241c40342b18f1a2aa454c42af8f2a2b1c54c428780060e241df428590622c0a0a4c899005e014c59088db15e626444c0402f80a62c843238645005e13442608641163e0f1c1de88db113226440a48666828715ac06cc041021100be585805315e614e429d84b3099a130426984d1090e191c1e38645077a2c8446d802f10ca2a8c51580d90f1a2c9404980ab02c620c444787cb02820efc1368a9081b322440488b2a805f2c943208b1f0c66192406c8091005e1e3414280930156058c41884130282060c3418433111e15ac54880e704d2050a142c14f033a0fc206ccb250c8e0f1c32283bd0c82192459088db02a6104c20681830d0610cc4378285087202ac21288911552198c06c861a850b060c32383c70c8a0ef41f88a950dee20c420d879508f20b8c0018b2111b622445548a7114d6198c586876084cf1fc43ec414382a22cc2017cb25163e005c0a98413081a08640a081830d0610e421982670ad62cc40a1815101c600bc1578109096a04141588287050a0d5c1a8c16d084903664a3838506ae0d4459880d908b92c363e887d9014e0a443f8825507822cc4439814306d12c2e02984c109a2191c1e38645077a190458f8b2111b622644c8866702921254592461b9642264430d4adb814e029435d40ef876203ba49ac1530431230e00183c088532c940b183f1019210a20a4c3b310c2226446d85750ec224d416480ef8d320da405386ba80a72bcc29c853b09661334269808f090e2b6c2358b0b0c8e0f1c32283bd0c76226458680930292230c02986490c6603bc59b8aab13d9014e10d878d04d226e45488afb111e014c59d48c3892203c20a4c8c3029215e2586c14d07e12c2e56d846b090e023c57985390a7612cc26684d3161600dc5864b0b965e2cf43968b13103e2c2c58d4b3d829215e259dc839000d2ce643c87609187024c2bc88c30176104a59bc9b90c82192407780d915f600bc25a4b35954a2a62597c78d029215e2596c12d04ce037a586cb1116561e3456e872c95b7121c0478af30a7214ec25984cd09a62c342388ada962f0c341794b0f9032054c5844ae990f22c5a0a4c14907e202e410d4adb878e2cac3c68ae916222c3c01b878d15b52c3e1f8814e95d32ba42bc83f101762b842098b0f0c76230a595c14d165309b410c4b238c662c764cd898096372ba41f84b1982a6103247cc89911f12c5e43d8424962b0c245984b138f1a20643964b1183da07c40784b0f8f1a2c2c40f872c961b067423c4b0b8156024c54881c5016e15e2584c27304312c1e0538108960b20e4581c795121d2a2e54585930e2a201a580c70f0b2d2bfe43c887b085d2bf64ce8991067d2bae32386450c69230e3c68093154a2bac54c857902c6230a57dc6330c9226e40744af982da230a57bc2f705f619ec5a5872315eb190458f4af190622122575c3f1138e2c940b1857895d3051c2bc4ae5938e2b8e5628a9895bf09bc56f49b98c8226e2570c831111d2b7e0a68a9095bb206440f81c095b7024c418888f0385)) (q (ReplayFast.packedGroup 6 0x26942508b7d1acd12862508d7e96fb35c46b98b7d1abd2f8e74e8e9b062a237c590462f9e960a147a645898c5e1622355c2bb06e604f417c46a58d4a1aac1e04bdd893e11ca5edc1fb07c62a525ebc08f04da08645bfcb7f042d2f5624f84950e892f4e418871d10092f464c8899d10e604e419f457d964a14742be494d964e15944a6496587be25925e7c19f140d18f6214844a8c27184c59346398c7218f41de4bcd83c6077c59845dd8bba1a425e4cb5b16c22db40604449964a112425182c7173e109a5e3cd4d0dae35ec6be81e51abe156a2e7c2090b9d2f165668008978721841048760977b05540f581c4977317bc2d2cedf1dc21bfc7618826809b16940268b1e976f023c10c4bb5862a236c59045a38b460bd2442c8db11092e8e47389af12fd2e166df82591b811416282854c910b2a8c4424853964e13e4587484f90a6213c6df8dc11b6e2e146d54a9b862a1c8a464caf310112216593869317ca1cc2382cb1f19b21c1407a48839d0a2324743487f90fe221235ec6bd1109154e35e88828a7f14fc2a945118a2235fa4d2c4a11b01221654d88848abb2a6c79a45578aae256c2ae8e6e933f155c73547738aae39a22b0cef30ac116463048b210cd21ddc3b985d88837164420d444397ce110a4afc021134921be0da895e8e231c9c1d6871f10dd11b646d8ba2816302c4236899e8c7f1c4431f428f83a20a3a503c0c5140d2ece3c585df1139240e0ca89028b072c9428e8582889700342254197808a065a300c8e90c010a1622b828487ab0f5418782a50d692a0e5418b208daf211c36b4bb1861e0dd25d7cb1f0132041a5c5c78517152eb6554872e97572b243974ba987c20f8c1d64ba78f1a1a4a5d1caef05612e864ca8474973b19fc14f491790da2adc48b4b9b82b6085a490c63310621e544904b9987be2c925cacef10ac12e3e0238108971b098c115875e8dcb1b9436843db87b60f741d64b8b8bbe27d25a4cb1f020e2d240844b8990fe220a59bcb3702b5065e06281970d392e1e3358b24969f2d3c5a88b3096eb151c54f861d03ca357a5b8cb1f020e2d2c2fb4b6d80d601bc10e4a9d9dbe17be54e8eef0bdd2d9e410880696cb2d644024b6393221bea5b0c077010208725adc07300f208724f9c76713e52d663c9879107792d5e010801f003219bc4d24ab18042007c095473995621ce25aac26f100f20245f1880696a717143038b2496a33a141858e86969f3a1c1838e84905f20bc2af4b4d963e0ec40258108968f1c3c418880c966f12bc267866300ea08641364b1d91be2c72597c0cd163b0c445904b1b90122f8c4034635913618d2587cb2709be2e5c27248179056205c4054b03900a2f1440647d58fae2f443ea4aff843201d410f43999dae0e6476c4ae39b561c0455acdb31b910b46592849708562e3c1684a8b8a0e023c1114a89998a2ad231bc63716392a1e01b81e1039129464c48bc712fd17a62f48b20934b15ac4d2466f848a19ba216c4fd09d104d6212813508591d8e3b186e90eb9292647288e9077927d647486030d2126fe57783bd0b7a1914402443d8226045421e856a918719044614995890a27d2370cdcf0dc236ac6d9496992d20f02318c99111b6294c31883bc92670c4429086709187239c4d78722912f0bdc5c582f490df0b0418788aa903f236c528460f8ac626dc1e045cf932a2602139c2730b2d13367a58f4d089a183a21dc57515c507c602a805901bd07b60f681f1166110a606180c507590a1621d8455164a0efc51c88c281e72a6c79940ab858e1daa017c14d01e602ac26884c1099a12cc579802f0f2a0a1426985cf15e610a43ca83c71606164a2e7c81f10de1c8c1d983c70e5a2c3c2e780911642294c1de8691014e180c1b7486f833a121c209845508ae0efc01b889e903f0f1c46d8b210c922c6c54585cf811e2c3a2dfc81d14921ce222ec0a7161910a6055842909a21304259802f0f2a134c22e8aa51546225c595445d95e61c8c1d98a99055e2c9456482c706e510a607980ab09a213042668af3005e1e542698a8714fa054c2df84d3099a12cc5798795015603cc54385cf078e226c1de815314e210a4243840d082604ec4378b1b08b9173e0558af3150e1344259802f0b9e26022dfc9c715fe2c92079c0ab09a212cc579802f0b9e18c2055c4d1096600bc2e78645078e191c1de88990c822c7c26884c1099a12cc0178b2f0c761e5426986670156054c1e38a7d14e218ec26684b30a7214ec269842901e502ae1d987610b7e2cdc4df86f7012602ac4988933164a2a5441887d08b9f264444b8872888718c44c0889b0b790b46592849708590a1626884d309821334259853b0a722bcc017828502a62a2453e8a8714e210a40ce848707e203cc396826f168e1c8c37b8487103e2a440e280b7077e19244c88a531302110c17182d10b9e11e25a3c21910de27bc048867708192cf6323864507792bfe39183b3033a0f1c1f88a950dee2c0c41883bd0fa2029c301836e8c932c841538b3a888715d444a8b250d06104a079c19d07e21bdc24386490c82191c3228b1f0aea225459286550826103454a88310d0610cc221886f148600dc54880a7038603cc024843507560422214ca89150e29c40178af30966130426984d108522bfc32287230e5a0ecc587808f01222c845418691014e) (ReplayFast.packedGroup 6 0x299c56a4cf79dae3b644ef8a4099eb399c73c4a4192c62902679c6f918e533b67658ceb9d1e32dc75b4ce997c600143074ce79ae235cc56a83e50ee1325e6d08c9699cb14fc6d08ddd192f36ac5718db3192d338e7658a9c99c3377429f4cdf80de088a66ec61d1b4236ca55fc37318562afa66bc2c106d13356337822299a73d4c3618a3e8997080c2658cd307591d960f080550ec9334e160829e92c3143c0c183728f9f25843e74cd188aa115c1df43db964e0f6c42949cf81c600dc4e780e6999f09a40e04ccd81362d22665c27b0969229e10288a68e0f1c1c1d6487b814a21ea58cc4f91631332641a86d517be2022663ce5d09511fe63fb87f89987218459c4a3990f62c7a41bcb2510ee28e2004c837001133063ca8b4690eb054c1f8485d90ea217265fc799197b1bbc1494a3994721d6a65dc86d0d6132e63c98cb89907357c6414cb98c061772641caa7050d31f64ef83bf18d73b5c1c48ed8982b08045ba477991aa3052143c61d145a152a0b0ced71db2277c1438668828f05840a347718ee21de41e04bdb829a2f6a5f1cdbf190237025dfc697051e167c5df868c96eb05341f847598456098c3ac49b387ca0f02306c15b0abd0ace379860c85570acc155431f863e26cc1e0403b806600ea51bc939094d28d651a8a37166526962ff85d08bd321942f449a194720f02417c22f078112de41784b70c123ab2383c5670d69179638385e492b7142c55b840c8abf142c551840c8a9731f46358b74896f2f8c6358c7d134a157c4ad84b71342152c7764a4599062912175cc6b18fa0baa3e7cc830f9d1fe65f187f88da731ac63e86d290bf2f8c42f45f197c617c20d0cc6b034114965f18c6b18fa269429247e998d631f43f446c598d631f43624aa798d62a9a550cc6b18fa2a8254fcc6b18fa2a7a2a3cc6b0a8d03d663580f48c3b31f430e455198fa31ac2a8484d98fa2132005cc7d001636546d44421990610822f2cc830bc932de5f18ea4996b31f46c94cb398fa3642658cbe31d4d32be28584f90d2532b613281df038932ae0ad84f9082d13ae59384eb0a1e139a01dc03b006132a659384e71706137a4abc7e112ad329e0a783f0994b056c27c840c994709e408c8bae994305841f844a998fa2f8c6358e71095128fe6418845147d327e1258daa993b142c649833c9937317c4974c99964e12c41008566992f372c6cb86f897d30c445f44c958af22c82649caa3011e2c82648c25516611fb63f6853e974f2c9c5528ba6991f054c60f4c8d8e5e2ffc5f44c8b8282034c1df43af875e14b2644c86d18b9051e0a383f0990f2c9c46d8bac990b056c60f4c8399062c947cb8ad31f31320e7cb85291f311b866dc86e0943b1bdc2948a1d13b5232e27b8b270a16232c600872e9903097463fc259077d229e0a788a698fb361c3cb8d8898f70f644854b6f8f2e214a208c41516de104263cc66f0e05015e02b83be98933b7c624496f92f225bc30a4c7781e63d0a63acb2707a62c9c29085cc9213067c4844c738fde1b22638c827105d2d761b88b5d06e531be27c821e949f056c5274c6d87a613e44d34a4f84da293a62dcc6b163e336c08b8546951318cc62d414582a6051227dcc6b09f62a22635ccad018e32ba634c99104121da2633c7731cf9269e24389a698cb056c5eb4c638a420c4427e8587174a172a630c0a306d1317e3c4878b07791d061e988528d3f2c843588bf50e8113ee27d80f50d3e336a62ecb211322185262dc821101118fe44d863e98b32c941f382c706a1250641e894094830e244ae8a4098af00dc02481bc98ab00e445b4c53877e0a9c2c04c51822230da34cc2c70a4e1a62627c37d01361ec2626c81b0e59312e29f8dc91bb90c3e18783ac98870c446214c498bde3cba622cc4506d1311e3308c42988b2e4c1b547318e621cca621c579141e0dbc620c09b077d30fe0a7840c868f0cfc03b834682df05bc3e4453f934a14fa364c9a50d9115264d2854890ab269442a448d934a1232254c9a509512e7e283815b08162e7c2064be196422aa4339473197c21cc2520ca41077d30f615c829e816f02dc05a81c48a9b2c9416387cb01761092279c4f30a9930ee1f88c398ace161a61bc037108130d6377878e862b0c5446f8b2098671c643e64c3187be11e2325c89b0c952d0e4738b42985f0f2c616c48708f101960b8843080bf017c032836898570dcc03883689853164c1e387108af72c9c46d857a984f2c9c57788e70e653096101831d014201f2611c1590872104a610c6ff1d85270e6e686e10e02270a085cb1f0096042a60fc507043116262d08588938327045e089bc983b20c45ac83bd0dde1f6a3bfcd710efe35ca60dcb250e9a2ff43ad4c198f0220c45708bcb125d305e7a58f4d147618ba076ce851d0e03b41814c1595462b92609c96516ee185a608c4430f3a2cf2607c75f0eba013424f82f0981b28241de889b130d302e0e981d712a1302640a88231665301e00283c0924b2bbc3c68924980b2c945148495180702ec2174bfb892a10c25fbc79517a52d5e0448b56945328a459242af95de0aba461caef11852d2e124824316610bde17d8b4b05ed2fce409882d10192fbe74286791d0d2fb6251804b05e12fae37982928afb2c94251857c97d32c9c5da873297cf142c27b8734934b37ac1378de88943)))) (q (q (q (ReplayFast.packedGroup 6 0x2b7e001856e8ef32644577877889e7081c3e2427584ea13ca3f0c6e90fc22b7a6b6c67f0e0d2b4e56983d29ab720c438d85a1095525b6486896c95a712545928d6110621bd44c8886d093e036c5c88d5b09fa0c4458784b10f2e080c1008ad30fa21f64383891705220f0c58f8d6d1096122447d874511e608bc6b782609ab72e4424a8b251ac220c44c8886d01b6356c5928d610e1a245c007820107b5356e58f8d5b053235b42434d6f913224326b6cb910dea127c4858657095608bc0cf819d0b4223cc3838567078a12c447d8ad317a92f1657689b11789245e3868707033e245a5e0cbc10fb535ae0ce8b7491f323ec47c83bc9ad305746b2cc81042d358e47988fb0e893586551818e9abb1bd4117875d0eda0f026adcd5904060804383819f129d2f6e0ce8bda9ab3142c5518b0e9aaf09bc64b40f9963e030c07c4d5595460aba6a8cb25096234fc37a8c1a9a331bd4174455984ee15522a2c5450ab11b2e3c6881b0d9533e6375875a992f1e04418880e98c314846304b4395de2a8c5a14bb98a3632642b44ae384d2210256fc7db17820ad23b7cae319c11db63b6876f1665282e07a855a93f339f443cce9319690e1664b8cf91b9218740028d18843b13f4047821c83db0e3c1c281ec8ef31de4608889910f221ba48bca0711271c3438347c191f627e23b8c82917711c2e4868cc88dfb0c44078836e81b7118c22d8ca501b62a8c0c784951649063e4e382ae81b7118c22d80db194903e6050810881b7127457980db0f022bc424a8b250a861bd423480f91322118c24f845b08d6063c4368af30f022bc4592854313222adc06386410c8a2cf458f88fb113223e45058cc30592341450386f510621e041368a5b0e1a132c383814d16ea227c0e280b70dfa1c2c27e8b4506221384111837115a61f9c449470b929224f43d987c10ee21d5c11b88f30e15063e4c08985031e22641d983bd0bbe1ebc4808917014e0c441bf83711aa22c32449c0a70fb91c2e38583c0831f2c945688b8b11260ef207cc6331899036e136899108c6116c2358469031e2bcc4188d550e4626041d988990c961cb44028491121a0f1406d8a3d0122056c27c8a270996086206dc26d0a722c7c50384cb0e0e05345ba889f15be071405b84f9195631bc10c8aff030a322c07c80db01ae0efc598813f079135563208b1f0e1a09b44368991140e132c38383c7029a227c59e8039113222c427c89e51aa7296c10c4d5195a60b2460d4d4f9b2e367c3718c969a973b4477141ef9ae207bc6b94d13878e2cf2364cd970d8a31cc64f86c89973264462e8bbb97761d0a108c21116b118ae3158cb8992336fc6e0825f192132c66898d7098b335c43b88d729787004c0078c588c7b004c00a863c90ab22640dc8bc28aaf21542ab448d891a155a42bc85510ad153e2468856884310842a745458842151242fccb110bd35266588ebc996b32c475d45118a2232d2250c4a1196915266f18548996735f46594d3f8a522b4c5924c3b98762c9a668cd3f164d2dae5b58b2089c313845934c8d991a2c9a631cc63164d302e0fb8c0a8b131c6c2c449258c822492442c885164d257e00f895e90df06bc4374c2591ba3342453c3dd114d1c360618c248dcb1c3437248ff8f22272c37988fe89db013427644ff859213fa645c0811915351e01b811103c200fc3674ccb963e2b046658b3099e31e4c3018831094d29ce58f811114e516761018083043116162ce85848d4b33c467786a50255351613689ba946b28d47a64b0b8c0a2c2a550c4f909bd0ade15b829e8d932a843644d43811a0302376c6ed1e9534de56888311a6d2b2e3c0881080132b2c0044d4190621e044024ca39b921fb25dfcca3163d1b4e58f81d3177d14fe369853e9a7f13dc2b28ca89a7b2b0442049bb89f226ea3e7c8870f9d34ee30e86e29a732b44302883d1a6f1bd45214b4598a215e2506ca13141a290a0e1c1c5168a070a5e3cbc7196532de7488cb69a6b18944198d1c9a6720e44064d3190622c0a697c7011b9106060c38181166134b6040836a8f6f18743db8d7294630ec45184b6b90ce257462e4415882a2dac20741ed83da0efa695c08b077d2ece2ff8bb284c723dc09883c08457098c115875699a70fbc07644d789ae2c7a3dbcd4d0f6d1fbe3f786c88d733d2c7a6860708ae115435c46a5800a1a9243dc87b163d229e0ca88a6948b3d0c522888d1e5e3cac3358cd28d1720cc3454ccf83be333a694c55d1e851fbe67e87ee850b28ec1424d279a2a0efa692c26f0e59325e64b824b1b91348e76b8ed9070a0e3459847058e0a281a3dbc61d0a961edc6b84d21806e071a68fcde10a9134763c0881b101529061c78a4098df056c6374d1b9af632ca68cc9c50c1d345e1e68ca494630c745184d1581360e3c1b544e189fa1382689c5b71ae5318618e8c6099a3177c6684d119d1e32da687c2bb027e0be22fac089042d135e13e84d68ba717d42e94d0d963e246c2b58ccc9a172c7c287836315822d22684c20104060eb2683c06f01022c32682c3b30ccd340e4c887688997080426784ca9a0300e44584cd18f0a28f25b4ced71db231f41c6838503d928c605083688ddb33447a646dd8dda28c436e87e10e15086e10d8b69043933fe30e8da099fb187437c4cfb9d0a3a1c44188c5166533e664b8dc90c3a) (ReplayFast.packedGroup 6 0xbf60cc8c2c83ab26bc3208722839715c42b78bba8217168c58f83b109f20f4c02581d505521274386810b018e072c171811b17d61c9c6d38853078e21d44c88af302be26044c1897511be236446e867b0b0e241c6ce82fd01360d8c58b83be85fb2c7c5af80c7076e1cdc46441cb8b462c7c08580c5018e1c341d883d300960754154849d13220bc407d8da7085234246d683c710a619ec57989810c9620c4487410b8b462c7c38683b107a6012c154849d05fa0b8c08d8beb0e4e369c43a815f1b3a26444ba8b1f009615ac5a6810b0136072c1df830d006e1b3a17ec1d50b462c7c66585390a76127402583b105fa1c3427c83d305e203ec1a6849d163e012c1d882f101f634240d2869c869b369c203865f07ee12046858587069a0d745a681111b8a2b02203c49d07a6168c58f870d00960ec40ea8ccb13220bc407d8da709f211e424e82a9163e012c1d882f10a7214ec17e83d308c2122424084071162342c01c858700620d742b38c3b169a057c2b54dc5920614da6d3c1a51b4d36b6244847899971c341d883d3009612746d680fb05e1240e12d8257077d0c2e1008902860f2c7c025830b060e332a2a6cb250a3615326e1cb1f009609f46d743c9822a0f226decf5b0d8536d604480e898ff191c32288f897eb1e5c4074bc981122f224e6c2c905e125ce28b8b308e2f2c9428d8a2a8b47168c1e9467b97ea237410486350a3d168e38b81d50552168c5f582e311ba23644838bf50c82214c579868b10662d64404858b0e6e22c22d1c1d50e2e237c46c8bf511ba241c2d1867b15e6252a33dc8dd11b2241c32080cd0c961a2a2d1c2a9093a0ecc4b889730cf619046da868b16b2168c526851e8b4713e4320853b0a7231fc3458b550b0e1e045ac850f0b16241445888b70b461224183830b061a08ec4e68b309b6b31fc42949cd939a0efa6d4c1ff0a42161a38bc71707a50ebe28b83ae8e2f19040ea871716c62bcc4298beb8402080c393471797d6127438b847315e62f6432088331786202a63fc7971066243a5f5c49d17d606642394c39932218d44c34beb95e62f0c345467b824604dc33d4bc38f221904529864b18d1167636b87211a3516362908c3883ab0f4c38781d48477056433180d30825075611d8da9163e236c577899103aa0b8c4c483b30b3a20e413e858c8b3b264457788db03aa0b8c4c483b31b522c7c0258a39014e12743868daf0e4e1aec26b4595834608040b688748b1b2c7c24e870d0e4e068c10084d7018e2c7c0258d9d10ea1bdc0af85950ad6029c5a644d7964a146c5e141d59b522c7c38683b103aa012c24e82f101f636b217ec123026e0bf211dc1d515de236c5b1849d033211ca0eacdb50f2a191406384d3096613042688da9163e236c577899109ae20e413e880d04de206463f8ac904762c7c13e8839093a02240878b6d15fe1c0c5a4840707fe0974682865f0fb218d40ea86f313b508ee0178beb0e4e01f42ce80a704760ffc2c686f513b536ee58f870d075a00bc087809b1699059e0b38b2498ff134c25984c109a236a458f870d18fe00bc3938bea98ff341c044810f01362d840604beb9b522c7c38683b109ae09f441c84d30966012c0178beb09aa2c925f5c7950c8a191c24e8575158e0bc40918647018e0b2407d8855075a2cf40d286f317d600f43ec8c7f08cd135e0638da909ad3676091813705e5059e0b3843913b52d0e3ca8895168509161228d9c89af130429c853b163e012c24e84d70762042c51c80a70d762c943e5854d08791b4637386d085ef048c09b82f69b6b2bbc3ca8831100936c62148a729b5f2c7c1d8887a9b5b12745368da708e536a6577864114bd369e0d183ac9b3b05643314d9b8e5e30043494d999b9215226cac7f1180e32026c7c90d1a8127e63b989f89a1f2bfc1df4cab96c20efa174c49d05d11d1659289cb0de61d1262dcb2715de321a5deccc518b5296600d8019003a246a292ce9310bd12de29284b6922f2c9c1e6851b0b0d1fa666d84638d921fa43808c7285ab21b4652421185aa0842174c2e9122e1e5c24a8b2514b21bd46c7846b08c6116c23488310f2a1e043c88b2715e6362c255875d11b22cf4104804d16aa356c5de8b1f0762056c27c8cab15222bfc68783be9b1f245c174879511be363a6c9c86d116136461e9894e922f0ba446d8b2711ba23644868831172236445798ba50f9a201458f8b3d078e245a6c8c2e911b6237c6c7cb2707a6253c42986b5040624226c6cb250dea08bc156c7d1055a1f622dccb25158e1bd42dc8a61045e0ab614882ac9b171c6c1044d89936e299c6584d57906209bc6ab8bcb1019361e07683e517dd0e166cb8dab196622d41c24d858ade1ddc2974a2584da2892174cad3164e1254592848715de3612156c74505d20ab41e04d85964e1e5456387250e5e0f643064d83890e056c28384169b0331f45b48d7f806e06f2307c60f00062f8a3dbc0a10f6117e62fc87da8a632c7c66c87b6884310842984d7d813604226bdc0a7169135e62ba82ae9aef206c3198c9695a72b4c1e98487194910ee577843b0c8a26126bacaef158a11b44c089d513a62cf20b7c20502dd1f862858aa919511b4e41887810fc10e260e886d283db0e240f645619dbe1582569c49d092a2c946b080db15a614843094d6f933e39f2669ccd317dd)) (q (ReplayFast.packedGroup 6 0x2e2a0d2caa91af1061601e88dd11b2241c5d6810110321e0440381678c82059c3208b1f009619140638907167a0fdc1e384b482cf0ec458f4125807a04041718bad164a049440f88db0f1a19045858b1f0766012c0b3803d175a0b8c092881f0c822c7c592849d030a00f416f8bad05c6049440f80c70202236c58583b30c82069456489ad135219143238b43163e012c24e878d164a108c40c89910216165427c872706c60bd43ff890710c225d40c185831af61f5a17ac641163e012c0638b25093a0fdc61682f5012a26e424286c0830b135c1834167990e14a40b38a2b0ca22be40c243078a360b1c5188726824b049459341858e4e15ac07c41838fca22fc2374125807a26441718bad024a1da458f82e1021621d2092cb250202206401e8bad093a234446c88dd120e135c28d82c70e4e28c458f86411595040601e82e3175a040440f8b2707a600f416f82e1175a0b8c080881f164e2d8c46e88d9120e237c4c8810b0d9e117c09284cb1126162c0898b18824b2c7c345863f16b1044e5268d9282032eb408083d907962c94392803d0c822c7c170870d0cfd040601e8641163e012c3238645018e264416f82e105c62eb4085849d030a236c58583b3020215d43ca8ccb0e4a32bc68488931b760f1c0a98b19167a218420784850ec225d41fc82c905e60c1c14183ae820300f40c288db16160ecc3208b1f0096191c32280c713220b841718bad02161274592879510ea0b1c0c185130a46190458f80c701f202844dc810f02260454080868305060492291c727078e054c0b68b3d14562184294852312ea1cbc2af8485116512d60508726830b00f43208b1f0096191c063899105be0b84171810b093a2c9c68484cb16160ecc25a84f910a6224c22f853b0a720f1c0a98b19167a31fc43084170cc60b244ba818511670c1c17944b5807a042c1708641163e21d459342f5964a2c7c025880d185a20e42b584b5057a143428a82f505e5160e087856b06060af417941a5964a2c7c025849d02e20414539827d0b06147409a810f147206941df4875893a135c44945eb8a3a161a265c209078e224a25acb1f164a01b425a81110ad6114634182bd085d069604f8da703490d8e0ac8439081d00f601e8bad06c60f641e587251649113e1d884d483072c9c551818286c7127417e42f586022b0212bc24516bd068e0ad8b2883072254349415f91be236c6d4403d807a1e0401e87910f2a13e40d18797175a12744c8864b02be237c4c48981018e2cf443081830a7614e41d984f9163e012c59b897505ea0c0c183815904ad060e1e98b0e82bf00f43cb879509f2245c59281a3163e0ec41e984df0a76161c325849d033236b44c887930f22012c5d6810b02be2c7c1d8804b021612740638647167a08244308bc9139a232415d83630305057e4c088d90412241c1e1858b16aa224c459887502a60bd40af8aff06070c3418143fb932218d43b441a3975a00f45e187910c7e0822092c995082100f6092849d034600f46858b1f00960d7417841258346342c58f84f900960fec1e98bad0216127451c88390506243c06381250305068e68583b1163d00f6228844f1a162c7c27c804b07a62eb4085849d05e200f406380c5121e20e451c809b06c6224c265802f0b0d00f624e8d0b163e012c227812508a214ec0d184f907f60f4c0858183090e10442068b190192026c01e889283072c7c51c8b4904f60454088856b02b2103420781831329114624e81a308ed049609285ea889f342c1d88b1e834b033c05d81da830711440c28183089e15ac58b83be8347342c58f83d3021606940d1889287f30fe40c286629a67056412c82169a172eb43208833121d33b64ea8292985b2c7c0258d330969049609282f087f71c3c6768c2d175a342c1e9849d0c8a191c47d847907f61f2a685c831121d33b66768b1f02160f4c0d181a5112533b65d6868a985b0f4c085849d185a122423c81a5034633b44498b1e985b342c436899108c22c7c0258bad093a0ec45e489cd058e215459288ff167a30b26b0c0c50061342e5d6868a99db2eb434548438112210a565c8331595332e46d8d60988317c443547f38fe60f0261cc66f060a2d2a616c831121d2f2602583b105e12c560cc88a103b5097e5e783ac84ab36fc6e0825f17c609541828b14977723440ea4bad95de2c9c1e98aef164e2bcc085885304062fac1008a6d0e0d2eae46889af18712ab64688aad1286322228cc519077214b2585c2e31322199a2b7c26f0add1b3e6848aa08b332d64585410b893a0aa40858b270d9e0b8c57788db1322207c3b4866712ea031c3238645163e0ecc0258d9d0f2a16ec59282c707961664179856b061a31045a648f9964e1e34577857a91932644526846111f11b3e46486cf1b852e2e593878d1552366a5afc66f17920efa367c10b164e1b3c3208a5e828b07ec0a24b1781120302464c70f02162c9c36788c9163e012c1d88b170e4a27544e98b3d160a28e405386ba962f127458f83b100962c9416382f091931b3c0858b270f2a1a2a367c10b15de2c9a34ecb270f2a2eaa097c66f025e2d2a33dc2390466198a2d1cb270f1a2eb22b8c5ef19da3b7a2b7cb7f161100f601e83be8a3f066461744619136147a203c0c9042d095e12b866287ef34cc08043b79206085a1a6c6451715) (ReplayFast.packedGroup 6 0x2e943c687cd0aa22674248845b09a22c7c5798641124a1e3441a8911164204bc25985390a76278401785550ab2055c01a81c3075a079c04284c28ab31e343208835124a15622aac99d124a19043c688351222245401b8a248aa3160424344c381e221ca12fc72704bd0cfe0cc855080fb04e40918a18807700ec03e803b133a13442598991011e0cfa03ec991164100ee26884b30982134c03e88db11ce23b459084c3163e0ec4459802f16760e3c393803a898701f447788ed0f1a2bcc0be407d80fa2bcc4c286fb0aaa0ecc2ee8af3174a121c3c684b30e5a2c4c41a8911098609bc0ab81c5019e105a2eecb1f179e121c3c6812f174a2bcc2ee8267164a12542c08d408bbb2c7c55284d109820ac41b482c7031e2c922c0c71d08f11556579807d0df612cc5d28415090e1034064855515e62e9403e86fb0966121c61f812f09a2134c2c0812f179e0ac22c0cbcf08520eb4041873a8aab2c7c261c78d09a212cc29c853b174a2bcc3968b13106a244423c80db16422cec2bc803716222b720b2c09512cd01f63208b1f02ca2f3c097807d12121e3457984c3090e1554418888e8aab2e945698478898704bc26884b316420ffc59d445f890e30fa03ec641163e031c26884d3014201f20b2c641163e031c26884b309a62e9457982e308be199c68284c302ca0b843208b1f025e0ac20b2c1650c8a191c3c683c7167a30fc43789310aa90596393863d0e76259c5908091155235d447e8b2502ca26e406c4555954a225454c44c385c2190458f812f05620b8c68282e10c822c7c3228647025e13442608b0d06d20ffc1638b21164a2aa46bc42b181360284158443b963e043c6be43ff89a60e3c1be82b0874f031401a8b3115822b8a0b2c4870b0100ee09784d30d960e3c484878d0a7214ec579837d06f600bc21483ad006a00ec2bc83a70c8a1cb40b2826f090634f21d3c78d121a20c4447880d04de21042aa848315810e3e050863c856300bc1d64285893a0bf2133caa504cd093e3d487dc849b257c126824f1661099e4738ae48437204c415880a825f04bc59082a5002e004400a8ba50e0d05f648687cc82ef266c0b9c26d006e1b620b2c78d0e5a2c4c1378554825f230408d80fb0552236c00084d10966130426985390a762e945798991182205940978641167a2c7c3b58331027205cc5548cb9071e0ec40be89d5055d05ce46084d101f605942608af3174a14ec29c84d30966046c000899111b630440978641163e1dac1368b610272236c1d880ef02f904be4c888db130a0ecc1b98369185604e4053817d02e6124439680ef0d7609bc58f8c3307f6130c2ee85e10d42086c1df812f169600dc0a880de82e7236c4c88985076630ac0be8a5315ee0bc41428c2b009e0efc1b9817306d2029c46d80c912c205dc6458b3104ce2aa42618575055d0a166658c6c84cf099410f417d964a301424a84d5077e013c57b41658002264446d8c111182046c07d82a909a212cc26084d30a7214ec5d28af303aa2c7c0b28af30002230408d80fb055212cc2698ba5054a0a8c46d8779090e2b144c88c1102fa236c3bc848703aa2c7c4c883b304ce2b144c888db056235d45f089d512ee256a133c1a318da08ec048808914b61acc1df8a711232251402082850ea60bc20bec7230c8e2cf421d89d51552068c1368c6d0476056c04880890d660efc4a28003006e254414286e717aa2bdc02d86e5037905965928a29180a125417b8af7085e27345928495023605940cc8c2e82cb046c24a82f70c6615ac00080c702ee1bdc4c888db18220aa400b81650c8a191c5a14165854a0ffc1338cb917c2251c04880e702ca0e8421a83a704d205f454b817513860efa133c8db0346289c3318c3914b629ac4188266944f121c0d18c6d1a2e024404482a90d062b7c35949cd930a0ec41788041123e1cb41df826f01360dd41988cb916c1270e126895e9353127417e474d893e1254378874c92b7177c31849018de225b2464c26d0cde2d7c0aa8662918313441b748bd81762afa35ac15b0d0d059e52581668bd717ac593415f91b6057c593446f95e62bbc6544183830622f4237436f87d61ad2035c07700d60dba3c1c783197922fe6cf8db9138522ce00f8019013615e41b74075810201d41a0489386fa026c08780c090eb013426a47ff890e056c45081990385154624388c08a030b1c61543b78a020eda085c4fb108e359c68d8da10aa234bc08547ed921a34c226bc6c309ad1f065938aef11b61a4a39cc78b0d211b7e048808515051b1658f810f19991b0651a8f4a8b2b020c0d14583854e228229fcb1f19b6045c553452987961a0c4d345238796125c23d44d7908a28fc2f28af30a890be61798b9105f1132e1718964896b2c8446e8900884709bc5cd440f964e1e5456c43f98f2a1cca1fbcb27158a309a1d7cbb506f22cea1b1c57916750bd61368a26830b331458f8cdb022e1b220b3c9930e7104963cb8b46821713ec4238d671a36156c30e8d4f1b2e1b1429f8c9f0fd904063cb890e807b040401e83d911f20f4a01ec101175a049417a8125007a04044c882e3175a06144c086450c8e069401e8bad020220644c882e3030a26043b4878102ce218458f86470c8a049416f82e102163424449815310a613e422f8417081a256c51986df149a1f0217acb2711b6))) (q (q (ReplayFast.packedGroup 6 0x22e424488a496cb2c9424a83df0f952d56188857906e915ce28d85728bdb20c45b2458b8a3617b2148c7d905221f42089c58b02252d2e59389c7174d2d0e285850709f22c8446d8930920b066c31a8904819f28ec67c4057819e015a59cc72708e526ce0ff86628c3f03844d98ad4872b187c001839494870afc1bc836c8c4734fc28d862314852cd644a8ba6965329242e04b1995a23632190c32100d5283e28d8311141d23f618886928cc3198447e4b1795fe14a2291cd3f0a11126e24385228927124c24d8b3088ff1c9c23f404980920d0a588c3ad0e3e329a587c2a50d0d2be61d882c717d92b964c88d9295c72c9c27b83cd0bd52b763cb8adc95bf182476f4add89b21cca56cc7970f1a27ba482c71512092b2e04e8d42955b0f3447e4aa192fe29444c480c7133a01aa47ec3bf0d0623f230cc8310c3129b61708a6c84a7125c1ef847a800f094c00342d585520b5254fc1390282102a53ac27d0096076a531c4870cc101ae2b5806b077d292e6198592947f164c59349ef84da27ba4b9c50f12e528d60ab81dd038520fe59282c7107d218e16482c710c606ba102c205040e1c9a4bbc2c712ed28ce00f8019176a236c64a8b0c932f2a84593492d877a16844964671805e19c2288c5111ae212842528d4d16f635ca1d0cb21132e0e82480c1a71201072e0e58b20875f236c1d7410b953e042a367c6cf164d16362c68b26944f236c6aa49fb97722c9a046c08d16411e76577881e8aab1e742aa44239036108a2e0c9c90b8108ee40c823a8a3f125c28f49ed9b522c9a4f0c7191b1509d61ce8274907720ec5e2400994ae0022469c8d319851cee6448b2086330c6439d44c38e32130a0b2c0c302c9224e04588928aef23bc2bb49cd97821f621b7c31b06dd235e5568b20828b0f5c0a247f58fea365242ac2e1179d18ae46b862a835f06bc42a4395872a3b5a2cec59d178d270e00e801915a926e6011801f15a925de293836a92cf142c5528c931655218e4e98b24898b32e459041218826218c0e2402d824200b4262496185f6013c178495b88e62ddc23e44df8f2e142c53a84de92a3295429743f987f22c9a498cd9b164d24660cc82e3093a11ca35ac507054a1ad2215cb25085e2dcc21545058916141247ec2a7082923060ad850716fe3212440c3cb077e1a0c1538d82872b3b644ef839490df1e34552873490c72a444fd45358a6a22023e0c3cb086a169a003c27b0232001a383c70716491e6e4048bdf100911d64848474811b02343c3c37d06851de61d987228d3b2c9c57788e70d3a2ffc531476195461f023a9cb9d07591cee04284f28e732c7c1d881028e272bcc23e4707857a15f2373c7e50f0223d2372c50b09fa1cd2327c0170022159c290836888eb122423a463d8c4a31322f0cd1b0e422f1a2eec7270c2d109660184248b83218c59c45778f3628f22b6cb270f0e2b1c2bb4559963e04541d581068aab1c4c6764451964a11441df4551964a0b1c60244c38f3a15b2085c10b19c112ce5338ad485633b842f7423b84de023c10c412f8f1a2cd2024c9ed0af100ee46d8b21054e0eba017c4d3096600ec0ad802f164201f2019cb2305c60a12017c03b0966134c0d1803b056231b45d28487194a04ec09784b309a608ec04483bf010624240978019005e15445d282b1090e32941548af305c200cc0ad848704da28940e480490e1e130a2a8c3ad0105130e46d8d6113222c7c52d8a750f99130602d864e88d316043e642ff85fe2d2a1ffc05b05f10e360488ace864f023c595825e856300ec25984d30562134c01d826d13dd0ac633b809103450936386825e80fb09b45db406b8116039a01dc06b00fa00ec590806b11ce1e3409784d10966130426985390a762e9457983b1071e242412f800f005e0ac41ff810f0116224c3f3837506860b1c4ce839b164a075456286bf049a121c6538491044a197c5d780c7130101f64618b1e807701ac473878d15e62aa401d8ac5153227544e98b3d00fa1ebc49c872280fb1e344738aa9158a2a644e989d5167a24346a0403b80d601f401d8ba5164a12543e5813b0a9a0b1c554806b11ce0aa43c684d1098214e429d83b1087a0c9c04d8375128e0df462e4327876204bc26884c115e600bc1df825f00820f1405080f902fa2a3c320889912fd01f64618b1e80d700ec09784d109822bcc035807d071a0ec42348af3007601ac03e8aa911b60aa419386470c8a35e2234cb25058e28c46158554864f2aa446d8d410e320c9a1c6caa911b60aa43c68b1f0c8230cc193c95b112107b61c681ec80fb01ac46d803b09a21304579833100fa01ac26884c100760cc458680a70f5e236c3c68af315b62c7c61983fa80fb2c9405582c7163e2864320872280d704bc26884c109a62c8403583b1071e22cc2aa406b96421b2c01d82a90f1a134425984c1174a2bcc58f8641186620d43e685ad04ee164c39183b300fa0c9c1718469144201ac0178727010a130c1e2890d0aea1d841648c4518c21542261cb250a9a0b1c02f8050864f2c7c57984c109a219043c6872d186616b42c9803b1642130c3b48559064e2c3431a80a70f7a1ce22accb1f15e61e3461985ad0b26130c3b484d10c82249441a8911025e18d41e289e1005e0bd41d64555805e097a035cb2106fa01ac1a14551814e1702261cb1f15e6) (ReplayFast.packedGroup 6 0x7fc3a044e3935e23a430087fb130912466af872117f10fa645f8d1e875723444758b2109fa0e121c4caf313090e162718ba50b0d0d261e982d4843f055405f821e8677320c37c430b86f22c8217bc961077d0bae15c88ac857b2c9415e84370855039e1d98aab14a2039a15bc3e906150a3e42c8e711cf90a1e4dc89c31642023c188857906862cec1d5839d12e622cc64741338a36310a057cd4d07a602bc58f8cd901ea2f1c36b8bed190a20d41438d9703fe080c6cf8dd51b5636cc67083851b92156c2b18b851abe1a942a58cc50c4a06641a4801d000a300c34b859f051e0e2434683b3014e193c25f84cf02650a7e3f2829f16650ab63778598850f02bc66c80f5178e2fb41e98d4d055a02bc1e982870f2e2c7c57985ad1866321415b80011a120b8414242b7877a0f143938284855b357c2ad8531198a0ab438e8c8d129d0ab658f881b0c4a325a143c19907a60cea057c0af19b603d45e38287190a0f4c0cc82b7050e02bc66d80f5178e2fb46a681e50c3a2ef41e982ac856f365c0ff82031b3e37546d58db319c2372415b801d06910ade5f182eb099e12745f5825f05ee0ada175c19906750ab60cc8c8d06750a1e0578cdb01ea2f1c5f683d31a9a357c2ad861d1386271408b82eb0c66300c646881b10aa342416f8286853f2af435f4287890e242c64b42558096127417840af8f2e02bc5928255198a13ec5e38bed03fe25046ea8ce11b56080c41a8c85022e0f4c6a683b10e4e097c320800106360b041568af3097e0a1c30b817d053e30ac2ff8ad511ea18743d6855b1b2e357c6cf834915690ab6592894104be0b0418d872707621bd46a686d7088a256c24e84910932357c2ad861d070a35c46b989c503de23dc2db82ad185612ac340862286971eb42588d3f0d7d0d261368be3006e228a150cb210542309a19dcc8514da193c00a8d0884ab080c100883d015e2c943cb861115e612fc2678b031baa34d438e8ce10a7614e40ff8941067607fc6d58d971a9a1294026874b0e7a357c6b983b117d6359c35583851a36156c6cf87051b6634246e482c104aa0be219dca070c220cec41e86250c2e194a19dc5ff0c4a20f434a80af164a20f43cb861115e62c0c31288170c2e20942ff86f51a6a07fc3ed884b06962b3419d8a550e921a6c59989ab0d290cee6ea8ce10e3a0f4c4d58b3317d60a145f581ff1a9a12946af87571ace0cec1a483850ab61c144cd8d6d0cb622c2503c90d0002342442a48b1855222ba308c0af164a0f4c0ff8611116220f4312881b17e918466ea8ce10c221c9c2224611907a18443cb87bb1a9a12945038d3f1932067c3278d5f1ace0e145f587050ab5281e41e86f50fa21a0425581990c9d184637a824d10aa00044868611109634fc64c42ad81361c9c42a825f0ace25c41608d3f06e20ab41c5848b18f525c61d6856719ad22c61e9871d129d193e24e8b3885730ec405282c10c9d0a7e15c8c3d02721daa057c29f015e045c0cf81990e3a0a1c4588cdb10620f4c3cb87bb13f522c66af8d4d01ea2f1c2ad8bed0c3a0bac4e189c51aee300a43ac4fb0ab50a1e0cc88310e3a357c6a6879715e62f4c5818b0f0c8233145e3855b19b60a1c5f645dd97d6304a14fc20104061c9c2ee80f519b620cc27d8cc50c4a080c10083d30f2e1c141d680010586304c24a8af3099e185c23c829f0cba194c32d865909120aa4458817d0bfe28f44b883b110e91b2e3f388928bbb17746168a068bbb2f1c5f68d4d1912357c2ad861d138a270c2ee8cdb022e0bac1e988311806206c31986170d96146c64c4c8d90622bcc63046178f2e2bcc40545dd978e2fb46a68c891abe156c30e8c8d190a270c4dc85dd0c2d323e1b98ad4991b0b7c1708d088c2f190441887970c2e2bcc25f84cf10921a2c619872313c229245908579015517764d7851b058e28c42ee89af060d17762ee844f099e03fc5474c8995f20b7c1708d08990b003c00b8d0898c318cc68e4c558c663132616c00f001a1c9a613c023003a0d8c5904c039b2e07fc6cf8dd51b5636cc6708ce91b91228e6df8a670416228a1b9c12302720dca5fccd671a352fb60ff8dd519c92f8659080f116752c3e07a84fb19b6189c662478f878e1e3c14983ad02ba2c3a46fc8df0ed12ab60108023003a13dc55642698e3a30ba0f9c48703e635fa096c0f10af209a40968c368c2b2c84468861497bf36dc6e64bcf990633ca2ebcb270622175a25ecb1f107a12f24c9cc4516411dd66b88d730eea1dec599482b95463272408c82b102126365da83111919187e3bf861e8b8f264c4c685c6885b146c216458b8b162c9a5d1caef17452f2644d8a10817f02fc06581c4905f2c9424f849d0eb621dc486882e8fbb0f044ab85fd0fb92f16119821c978701041794bc185420ada594c3bd0c6a2ca25dcc98317f226022f9c5f3163d2bfe40c808f191d20de41b83c095830a8c15b492b8fe224aa54acaff024124d627c89348297052c6504445893e256a21fc153152910f621e843f088a2b025dbcb21175f13dc48a47879642022c3c343c99a322c921d5cb3b07560e6c1e48343026e34aa5d6c02f04a52e9e1fb8b2490eb21d434a448f964a123c219842a973b2bcc320890e9413282431a89828a0b0e742824b9b804201aa5bdc0c712fd2dce0a980171a1213e457f48a598aa)) (q (ReplayFast.packedGroup 6 0xc960478b2a822b04543208b1e855f053c0ca8c3f0b06070a124c0d30cc5050e0a18b20848728d42b5414386f2192208ac249167a0f1c1d88115009612740d4824c822b00bc124870d0762191432385750f2a2b1c08a84d903fe090a08ac1151642191c1248b3d0de619142ba879512da057438684fd10aa050c03e428d84b21f62124cac7022a19143238b2111da15d415780010e1a13f43ca82490a42132435f87b5064d092600083110ce2080412642158d6a0bd41d641d392ea22920a4c27b05062f820a1c6450c8e15d408a8b210f2a1bd42b18143090e19fc01780011212195a0a1cb3d121a1e3a09ec71905261e9c4064115805e031c14688db0c8e19146bc850b0aea04f43208aef07a6264412481150f2a2b1c1d8803d15b61afc41886f50e1e0a440e985550da205740a482150cc6097412c814313e60f046078003167d05260a48831090e1a820a4c3c110ce25d416d8679064a1d340a48af683a700f438786450c8e15d459e863510c6217421d414384b2074c00281430fe910ee4f98c0e851b1c344c88249022a1e5456382e3007a1c9c5f586450c8e236c6bc813d078e1afc41886f50e1e15d41de850b0522054c430885d0cc625d43f88968849304f41248199018e0ec4025849d0c82332c322864711b635e40d48c6d0a1609341e98487146a09b461f813b1a19092608a802f0f2a2b1c35d828d0762332c32388db1af231b42ba850b07a6056c243870d04da21542af813b0486000468489091529090e418890d167a0f1c39384450956363402684d484531acc09041a59052169209ec6450c8e069208ac11513a6275459e411591b6045428582ae822b0f4c0ff80a50a4200bc56380c709d20c6c18e8641144e11b41228dc30dea0ec408a849f0876031c3208a73144e2b1c23686450a4200bc1e38153167a18d44d988d310c608a412482430cde0dac2ac852d132a2a7a08ac3b114e620c41228a4f077e045402680470eaa1c742d1411585760ec4052887b02120be413c82810452045409b813f027a14dc208443b87620eb4393804708761c2408445378a6e265237dc90916211be615d813906d51ace09d840c8c1b215430646ab805e2bcc5c546a1918e11f4485849f045d1a6e55b8cba8d2f26bc333436396420c441b1468d901a2f2c4074681891222e2339c1590cde2a2a32cceaf164220a456f46538f02204c408464f8f0220cc47b464d848e0df4565462d805e24ca082c08f183d013e02780590209189658e861d976a2c9a2f5cb2709f20f340ff85ea8c2f13f41c2802f07be13a22dcccb71ce21fda269c08f159d085630b820303fe080426984d90f2e0b8c10a86410c8a2c7c609895b1232097c592849f000215d4418890d0b71185e57784d309b21e5c5e9894e8c23270c3bf8ce88c1b0ec44b846018bbe0b5a2e7cb25058615f22e4cb2709f2245a1bfc8690e9e25741bf8b208b7b146c1b445b787da2dd22d9c63316cd16b613686a08b471c7c4a7459d8dee1bd42cccb990e2d069646d81a48b132c9c47c8c0118b5158e28584f70ada15d45934531964a2ea451544f5818e2012277ced712b23b62216c3110859138e59388d50b450d262438348895b0a3c72e877288b707d41c5440f89f227b216bcb2105ae2b4a18ac2810a5903fe07f88211a990c0618082fe8617164c2dd42f1806e03aa16bc2a90ce50a1e59086b30e7e0aa430640ff81fe2c9c577828685970c5446d830b16b90a1e2ce80ff094a0b2c07a8cd9164e196c326865d0cb20b5c1638b25050e0bc438d8bc885e32c9c2ba821111da103a16bc49d00960ec417882e30df618b42c488ed04210b2e6af8d671a3635cc1658b270c9a1974412845b1ae635c43bd8b2711da26144c089ab05ae16cc1fc445b81ea336432c865d0c9a0a1c48687950f990a1e477879f113a1a144c242118b7a05f20d4c2c10a6103fe108859d094a20842718d5f1ace346c27180ff01ea33641d88d731ae207d40f7864d05c60b7c2c4870d049a24241e381a915e6173c59084fd050d06a642a870d0cfe253a07fc0f519b235cc6b881f501fe127c24c8495164a116c000831b07d60ae4160836f107a1bd407a8cd9138626e40f783b109de35c4137881b1ab62d64256813915022b5427a848b0112020432b81a9042d03fe07a8cd903de26e44e1856307620c6c1f582c106de256c17885390a7603fc54083708ac703d466c856307da09322b1c0f519b21c344848479090d12b61b884ad0ed513be29c8a811ab60dc43b58b59095b029c69f87d088b7126407a8cd910aa07bc22d80f519b20fb4126445b8b3214e42b1846b08b62b5440d82bb049a342444f80dd165613bc25684af16620e043b5459981ea33643868909129d158e07a8cd90136215429c853b0716206c59b824d1a12022458684ad1655138e07a8cd909c60ec4025855b85821274298c2df05e1138e07a8cd90e1a06641378855049a342433f814d1ad607340e28486842314c447286590cba193427189af0422234459088e711ca23ac4bc855a8423260c4868210836306c453a4211906a26bc32686531606181410886948ab72c9c579865b0c9a206c3fe87fb125a28442ad84fd11862c9a2adc55b011e15bc0ad455b92821bbc592859907be2812298c65d0c9a26bc4c28af3130e0b8c2e487fb164e304c5928941164e) (ReplayFast.packedGroup 6 0xeb448482f48fcb203c59344118d06104231ec63d106a33144478d4d09f51f1646d8a988f1f192c3c88c6884af13e412b4749948e1f92366ca550eb9092e1258c4a8a2b365c49641a5834a17ba286c5150a1a2cc234cc10f1b6919c61ec83cb174d196637f8ec31d95187e3208cc88bf7023c55745a38026003c0ce85a28bd7121c51a45b5966a2c9a22dcd711ae607bc22d8ad48b371254431457385c60ecc4bf451385c626744c045018b4a365c45f448f893a256a23ece650f1d10ae02688d4884709b40ad8487080f0664543438b8366069c47d874887070dac5cb8370862b0c441e986710b990c3e5908487146a2eba13ccaef0c4108d673386cc844b159c2b941e9890e32920d2c1a50cb1062e189830e83130b8c4c1418181a6101a0b4c8f1164d019624b80648233121c54841078a361402081c4fb09223532066cd5f0ff9028e30f8cfc813f1f947388e7880ff2c7c04f804b0ad6030c2fd407b8c6a21741de404f82d210c2014cb25058e0f2c21580290d06125441f852702062c9c03f82e305c21c9c10285670146173436d807b164226440668b1f0762010434c80c7009e0be203fcb2502320ec458f86410766040c1e5810700fe2fc457989850c4a17aa066ca8f0c82033208ccb25058e0f2c21580290d0612544b04107964a12541348103164e0f2c320807f15e603343e68b2f16421e5c5714103964a0b1c1e5842b00521a0c24a883f02062c7c1d88961163e0b7c6d84103964a149c24a83cb107e0b1c577864102060b8c3938ba3078a028c44f88ed0f2a05f2081cb25106a125413487950f7500a65928527092a07a41638019013a00a441a864102061c5c577810704d21eec2da8cc90f2e09bc63c8088820700a4320809d164a149c1e58495107e2c9c08182e305c208142b385cd0db62a3c0668b2082072c9c134807f15e63324081410795de19041718ba3113d040e59b85ea80ff149c2cd4029964a0f2c2938b1f076228ac014823d00ed00a60148b25092a0f2c41f872705c20b7c1718b1f0762149c5158103085201fc5908ad7132208d434c87c515de159c593407b95de2bcc59382070ad100a658f83b100520a0403b8487164a12541e58479163e00a429383150a762c9c5798bf680ef031c56b4029964a125416383cb0a26123c014810700ee01ec1c1808107162654389847d08f206040c581890a722c9c13482250c660462112c0e5018e2fda08cc4231635041e5ab8b1e82072c7c08783b1013a2c9424a83cb107e149c51583d5112610a4112810680532c7c1d88bbf0232027413c81030052031c59283cb092a20fc4cf8567164e121c3898bf708f1267e59283cb092a121c59280c70e2611e45fb85ea93370aa42624993876626224c3c719186925e659381ff0a0910461e5841092d32c841048674819f2c943ad80cf13410a2e6b18b2484ff0a2c13f882489f713ec68d8cb316fa21d24a1c78115c124ce6398ad519f924b669d8c4b0ef624861258828920b079468d45db8aba2912299c5330bb61cd2480c1e519f923de2838bd687c30f841618a2888572c9424a842a870f1c9c57c438191420e041c38bcc91d72c9c28d84e11062040246ac04b0ea9234e285873a917318d40d648a58a360b1c51848a392861db46c248478622211a44fcb630ef2264a44ec51b148521ee188851b1a12185a437cb270a361382434c565108d218e16383b10d450bfe17f83090cdd217e68f84ac85ff0bfc61c469993022ee4312869890b307e457246a38e4e1a8c1d6484d8e363322423c51d03fe185a18ac3b506291a7e48385b28537159c2e44297852e0a6c34f40cd95e60332417c86d132222e2414cdab19f9209641887d090370ecc39146218c82188240bc49716290d6608a879510090d3e1a783590b0d20466d98d9888931124592480f9a12141207ac0f51a3632cc5be8a0a8ffb1b446b38cb30922353450547fb8dae33fc3908d4c87d321341f447058dc61d3c42785a50e091fde24a882e83431b440d047e59d2a32d23edce951a911f2674a885e851f267c14747a7933e39fa3b9c773051d1e3e3b98e7e8a93372c2a4477b9b963382288c5111b451d862888da48017144400544a18942368a3a7c4a11b491b8e250800a8a97152c37146d78a96368227dc4fb0dad1d3627d884681eb03d436b474b96322c921d5c3ab164d18e631c892c8e9306e4480474195de248234dc69b16410b2e47382ca8b6f06742db462d8c5a31d239fc761164d1cf61378afe887f21bc59341fb83f610fa2dfcab30b7d14163a08b26819f033c592427184e21412398c1a71209188e29086228e2f239c5194559832a156235dc731164d0e165938521040e0c741c245e1870a2c9a2c1c3d915b9157e0078b72891b375427d884709422c7c66d855f022e17842c1848d0f02347c35d854b15c23532384ca4903a9170644c88e50b810fa642783e88e0b347c24643e987d21232368c0f5108d1aee6d28da10dc111260b884488b4b36ac3808bde8b07002c6d2884e8abf2c7c66d811703410af62b580ea83d32c941e582bc83cf2da40f381e91a4515660b687c8835b266c3198bb8835706b40d580e88aab0ecc5a445378e3a253a296c13b082513a60ff82448957023c27e846d84022caa21dc6f30fa10c9e00a800d1a121652178c07d04da05541df856b05e1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7940c48f2b0b8a17ac28f8a591712221c17184d71ea63d0c0798b951dc63b3c04f876f19fe22043d68ab115e230cc3a385470b2616bc66c868512fd0936310878d0f7a15dc5788c330b2616d2109c641005e2bcc3c6857b14a20a7431841d3814231120e7c1d316422c7c0cc81890bd6121c025842302b622040e1809b021e073c39c41d395e602a43c6802f037e062464388db1a7e0f2c4c88b1f15e6066424386510a3e090c1718d051302031c3628b49114202840e1814f05be097a0dfc1990312126c054878d03a620cc579802f033217ac0df8b21158e06243208621151e147c52c82e304262ed45f4893114261f2a109cac704a623bc476817c83a706fc59080a9005e2bcc21f878d163e121c0cc85eb03120f2c16383b11686108c4d38c530af2106404d836a837f02a40cc81890936236c3554189815206240df881904f106fe12680a90f1a2c940c48213158e19045778621093a086c547881d01522bbc3208b2103321e342438a3514b211ec23b857907b20f4c1718be917ce245459d899d05520fcc4c1898f03a606fc4d8853306723402126c19901522c941098ac70f1a2bbc6438d90831302a4577894304ea2c843048ec31d5e375466d86d11a9a03d43a785a51a3e39740f280a90f1a084c58f818919fe1dbc04f8ecf1dc61c046d586e310a2153c3b985f110d606642438f3b164a093410981991b2109367c1843f1e56154c1268eeb172a03cc7ad87cf1e963d3422a82430b46097c02583b101f109d60cc821301522c94563878d15521f141ec894e84272bcc1098b2501521e34017862104ea2ed43df893084eb02a45928213093a2bcc017862104ea0f643df856c84eb02a43c68b25158e2bcc0178c870426188441987bb17b206641378a590bd6190417e82e304a623bc4768d8e84a72c842848a211229084e1098af31285084e72e8dd503ca336c6a680f515e602a43c6818919fe1dbc5928ac7005e321c59086091d863abc368874f0b4a347c04f8ecf1dc61c143b985f110d610fc79585531f06066458f8f3b042609bc52c8eeb172a03cc7a1888d1eb6135c7a9883114c21b2c376421381521e345928af3005e094c41c868d1016084c32285bb11da2432129c0a90f1a2bcc0178b25087e2b1c6438b21049a121c0cc8b1f04a6031c32286470b76158c2c9803b078e090c546425381521e34579872c849b1ad459041db998a14fa051c0a318e502a660c80a883272bcc1294189977a18cc62640a9815209340cc849a81532c9c0548b21049a064c4c8864107be125c0cc84870cbe06220c9cb21163e0ec442a89910a7214ec1ef851b092e0664243865f0312031c362819301560e0461781c3029e0c1a0c9c4cf0ab2159a0c4caf31302237446c8d8e815302a4593824d06222bcc28d8199032619045478a59061e26740c440a9964e2644188853b15e6093428d8363058e2c9c18883df0a3606640258855076228c450780ab11662284199833106ee0dec2c38d6d02da02a413a81da86c72c7c3208a8f03130b1c24b8199185e17ac52c81890af2286213ac1c304f619f211bcae7046d098e2458274849b066454a8b2715e62a2c590848707a6093424e82630c5a1e5c102846884c70934593864115e60f4c0cc8487093a197c4c78eeb0a7214ec72e8a8b164213dc18886091d5e17ac79d8b251a9a12943718f851baa3b0c6d5864f0e021e04419821b04c6214431e82771016153c3a78a59103a3d6c2d2830f06c6347c4ce839b0ee6260c2f88e71136221ac63386c110f23b3c7718b950d7a176c44385ef09ae140c7a98d111e8639e40798e651e5602bc20485cd0386143c5e64a95964e0f4c4a74a8f8f0220cc13b4a8b849a06642438b2707a6127432f8d9113221e04579868b13c21da2126cb27049a06646c848a9964e0c4430547ef9b561fba0c9c487163e0664590831109ee050c12185390a76012c42a83b107aa03e41d6814f038622a40f181df11420e6c598809b032528ce0a78726849b2c9c5d2819910c60b7c2438b1f02b6093460a81cd03851dfe579849a81c303843bf8a32931f26ac4c7898284c706ec0eb8bef19a6098c2e8837d1a7e117237ec1d7037633ec55e82628327064c28786fc8b231abc277876d0b21290676b8ed9147a06ec5204a81813a0df45864a6d876a288a3e5c7ab0fb10f3659283cd0f9523f631288fc942336cc36b8a1119fd29464718bb2948b13e46114a439b821fc46df41f78046008407641bb837607445f741d783ae07dc5f74a3d8032006c0764135964a1cbc1e58d3f026910fe5938ac7087d28ce6038ad4831f23fc0c745bf96423abc3048c70846f26642df4227846e089c4574a27862215e458645f98fc617e2508c9b90d49076e24b819903b518564c886148d2f234434b4a0787622bd43bc4a059a7e0a4203dc20900f51e763ce83d3123127f66c8894f07b223e24d0c2910781241669d824a87e316e475b41b19ace24120b5c16b03620fc220ac78d164d063e2c98aa5031d099e3c68aef04cd05060a08414933f34443ed49959ade1d2204fce65013d23c667f8d3a88932c942938448813f1e9c04f47258aea1c923f2c487164e0f4c3f2811b194923561e989fc90c70f4c14243dd87ba30fa273cb270a360f7c273443f964e271c21f485d83fe318a407c99d1311103e2078b268ffb) (ReplayFast.packedGroup 6 0x40a03fcb2711da1ee2036c1911445019e46881ca80cb019403388d100da26bc585807f00ce019403689af11a22c2c431407f91f20f644d4406d80ca019c0368067007a2c7c03f8487033227f457985eb0096127403288d107a6218c5b18b0b018e0ecc27c81e9084609b40ad8beb1b3a0efc121808919be2d22038cf2b080901b65938aef0131019e032806705fa0f4c20a406783320274032806703aa23a4472890d0c3d019e6e1806d00ca34e4033406d80ce01943c0806d15de06644a7802f07ee27544e98b3d02d501b660c8d4d094a336c07a874f0b4a2c7c02581171b561c041e8806700ca2b443c08b2100fe3abc7958b270332121c2f58855093a098c32f8eeb03ba02740d68cc5042a051426b8557051e17c4036856b1eb6253c72e853b1cca027c4388b890282006404580710c8e031c035839b1a6e1b4c35f86f51062029c6c385f7021209ec07384cd149239c409e8e7919d61122038c01918322c7c5938b2100ca06b413184f71772267418480c3062201c20a0c07f18322c9c2438b1f10aa01b414282df033217ac2b58b2109ee012c0338065077e0abc6a3842905ce04240538d3680db2c8427b802100da0abc2b240719642022c2438199163e012c1a38345054a01c41cb839304be053c0e18bcd07720a0c51c409d95e6253a036cb21054e0502033cb250796019403389af0c822c9403688e7092e0664243866c80db2c9c0338641164a30640368199090e29640c98a8e80db30645928b2700ca019c4d78641092e0664243819308f219b41718625177226741874067964a0f2c60c8b1f164a019c6a381e10222066424381c3029e2c7c02584a308f20b9c07c872680cf2c7c590807f164a128c033878d00ca239c5778199090e298c32f809d004211e40c48bad15420ecc03680c70e5a2b241e6406d963e043c0108487009601ac0368b49073a0e6c13d8283012a28cc3e043cd80ca019c3c688e715de1cbc3d58dc312721f52184c01f17350c1600f80211541019e58f8b2518322c8403f8b2709ee128c0cc848704c621541e680191a8e00dc0f082af060a0c2466785650a1a138c30585e10852097c29d8061086a019c21743cd96422c9458f8b2709462c941e6851b0a9a0ec41638b5501361a0a287c9cd12a610e450e44499a962e54079837b08420d8c3618f5318ee3cec50680a71699101622489f10d860d8c20284208a1307945fc450386c61082271c2df1401135e6ea876e899f3b2c0dd8cea82e307940b84405880a126e44580f30b8a3cea23fcf2f089111de2ae888888ab15747a240f381e62222224c0f31e8910fe7688ee487e73b3c43e43e19d9e3b921e8c6e310a1002e005885087571b8c42743958016213a1c8cf830d8d0e067c185e486f73e1436343659f0a21121b1cf850bc90cae4bf832b13010d5e048869086732bbc593404980922c82199c01b0ce50c1e3928b26860324fc45142ff8332126a17ec3d30ce10bbe2fd8b2080ef190403b42bf86020bfa14ec39106ca23143f586290cf109f647383aa84c714e4131427590ba2c9a133c3e11649094e10a854a849f08042db41fb87a207ea126c6470e61085627d86d683bb1b4c1ca41a184da056c04481a0839f1ea43d586b0834307fc27c8cd48283050432441718342346a09ac5f110e102665938ac909c501fe032807f0a86170459e813502e2370c04c4171909a1c220b5c78110622b4437a8d8f0e5a27d4301824e826b019403f8267164e06645798d908133019403f85c10a862cf41338b27033233c4418890d0f362bcc6c8407f80ca085403f864103aa2394474870a80ff073c03f81cf163e09f40258215164a05c424b8065164e1e3455288e7026a205c04c83b1147101fe592849702e2066458f8a7503ba09f4025885507be15f438385cf102e01fc456809904be28e40b582ef18610856592819915e6126a0e7c0650f02073c3208215164a2bcc126421583aa23944748206839f1e04032869d042a031c5e58ae104da2c7c0cc85eb039e0ec4686424d8332126a10ac215164a2bcc0cc849a842b1e0441880650e5a20143a387ad1399084e3208833121d073e59284a3086e0f320dfc0350d31063e4c886968313121c0cc849d129e197c57981ac828b36ac38088108153122423d409d964a314c291845080cb01940c4844880cb02a45778065015202743c68357031d0196054878d031206fc0a2864115de02740e78b21138e2a9447e8064828b06246e1409d813a02a449281891b8502760df81990efe084c5908199031206fc24b80a90f1a0514617809d0c820194590414584262c840c48145163d0276320848707962ed45c98313119615cc4bb82e10e2202741574065833217ac03285271502349448d40658796149c15f843700c9084e0cc81bf093602a43c6802f0b11081e48686d4837f02a459281bf039e1e340c4820715de084c47788ed02f9084e57786210f1a1efc49842079642121c01783d3114e18b4103847e839f19043c68589005e1e720dfc1891b8505160cc82f5028a023c35a8215031610a43474189983206fc0cc8189093506fe57980a90f1a073c72e8833005e1eec1098b211d5e09347758f5b1baa35342528af301521e340e7863d0e0a1d3c2d28d1f0ee617c4761860910d61904547862110661eec69a8cc5005e3e0c0df8f3d0332)) (q (ReplayFast.packedGroup 6 0x1944188673005200241e98b2111a226443cd86010c8a191c29788990c6a317c1e386f10d1a2fcc40e830110aa0f4c3398b2111a21db2366cb2111a211144ad875d0eb22b4a297c673164220c43cd8029132223441e986010cce137642a83d30ce62c84468891f098a0aa44308d1309b90dd60528374860314bc18086cc8edb131415484dc8eb30aa418084c48dbf1e8c3de868c8ce714840ff8314865b2bcc19645b98a862ca2279ccf50b7107b65908991096a21b431a84c5130207b43398c7e89bb0dbc45685670b1a13cc6b643758a420f4c59088d10b46159c26e836f05820aa41ba8947098913ce279850b0dbd1806590878d005e04545628aa915322c4c5b18a530aea18044ad46a99ce226522b0c5530ac116e672e85b8865b11bc26e86a905820cb45d845e9948e17a21b2c96b172a31dc2f8836308420d944438b89148e18a228cc5a319a1126629d84990a311cc672e85448be72c7c2cf87590be5151604f877d12d633ac5ca8ecb0a891c965928f3d0b8a1cc22a2ca9d0a89158644385610e491d6e29886dc8b0f176467b8a57045d0fc66d58ceb07e207dc0eb858680132bb4004474995de0d622a2c6bd1a5211dc2a2474797122e54398c8870e4b31dc2a2c37b0be20d8c210c54515e610820d0c0651abe2c7c08b8cdb1baa042c4e181a115a91b763be8ec30db91c2e7658af30a0619ac03846e19cba1a221f0c3e118951b7633081d107a119c64938ec287c336ac66e43d19d863ab4590896b07c20f4467b406780ce2c822bfc9390afd1986756809f0efa133e7568b2112d60f8426786688453121c0ad8229134d194e088810f0cc1143e0dd81d71b0e2fbc4ab850e88a702646af8aa708a50bde09f82f68adb2c7c5a280aa8a67336c0668d5f0a7e114e2998a2d19b90df659283cb07620b1c24a8c050ada3112094c6e113463372093cf4b1e9a113460b845301160df409480c1024e2cc21c9c39b12e504c636e8671026218d455e898f0ed90a7e2188781184a18d44c78c690e36356c3298a55053d04a604583930251175659284950ba9116641e8458825304a4060470798b232c44338d151856189426246599d861824671443f9a96196421f46ed80960bca371c8db1a05099612882648dc3336407a8a11163d1b5e43c8e7118cd0b0e161825e82971c7c484814a8bb33b5c76c86af09de17644b1895d14aa3572365c22d0df50ac66af8d4d056115c63048ec3133e14c45ca86bd19d61b2a173c2e7014615c2324c09f0bd62e24443839108420e042f8864918ed028e0fb81d70d1e028a36acceb0d1e31ca365cecb153a1b545798d2911160e4436584208dab34a444583910a8a1b2e1c086c78be217dc35889d08a073b2c21f8b950d7a2a7423b8d290a05184662586110495094e5ac825307790ac654e82b11dae3b644ef882712c632c466346c398ee17c2358c1411e550e5628483948d5714441ca46998ec20e52284c5090ec11a5e0d887608d230f9c216424b91e2092c414877a8d1f07dc51e8be2801326b40044649972a25ac1f082e70c9112f625e8b1e8d1308d41f845e58bca30841f94679927e3572339c2c9070519c63c289a48cdb171479d89d08ca32f6c43445038be20d942814649846a0fc476546298c121792310c9d10bed180e6cb813c8bf70c44273429d8376075c14e43f795de0fda1cbcb27034e0e5a284c74d0a1202620d8c0cd0da206c22fbcf551b790d967a983648be33d4c6de45ef9cce1e9a1bdcf5b06f50e467ad839087e71f241f945eb8be20fca292c52510d517a63e4886a8bcb1f244384215842a1b822edccff0dc116e62dc87da8ba716e475c45cd9a223ae209ec5cd0279135e3c084d6860b006418245158b9a1452199c0230665173e480833a8b9b05c43fd45bf95e606422ddcd971562299c5e745b795e611522dacb21156e23642f445b3964a0f7c45282b9092a20fc2cd44bd8b4212f22c3cce708c505c60b880988afb20b459945778e3a35da2b6c09b08a102b617080ad0e4d14c6761860912d502b605685308a2b079428a45639d8616fa2aecad10522127c24e822f138223cc3fb454b964e152c399454d892a09a214ece851d0e220c14e86290fe62cca2a5cbff0e5d09960fb82648a930b1c4b0430b86162c9a299c2151b65148e18987b68a1b14dc64b44e38bfa1f8c3ea44d795a21bd441887dc899b1c74581445590623182224c6890d0a23d20c4c62b0311081e5ac8206886b18246a5443194ae20ea20fc03d1a9910766a682151b2e04f2070ca6701c1099651e8903169d001e0ef8265000d106e1de8b590dde2732202c2c70a3610c2070c9b701c10fde3ca868a87a33b2c51e8cea85970aec16541ad805e3642038caf31e563d6c0388eeb1891062641881ad1172192c0c443cd82b62c5a1dcc495185d0a6e14d8b26872f06cc3cc85ba868f0c0c20d432385b20c8c3ad430f92120272184c8790e9207dc51e8be318950bf620e841f08250abe30482af16410b9e6cb89df18d60abc49941039b2e02646cf8d5f1a9a21d408142af94862e140b0427b937a2682129c2090ba5090e6cc89210a91077619b8b9e83971c3c5444193912a1f120c8c70f0b65062638c8b0282d73cc422a413d820604f44828a2d04a505161ef842c828317145c3413d8496040e6d58db31896362449640998e9a) (ReplayFast.packedGroup 6 0x375460c800908aa0c7408b80851e7619ac11b8eeb1abe1d842d28d1f1a9a129438286091d8620c41478e711ade17a404e8cdb0c82193c2188131053e2fbc7578e5d0a89027603387810016002411b83b1106202747428e870376075c44188c512ae1afc47a8d3f157a2b340538b33188a2fcc17282ed07a6121c2c0409d80121824738806500ce30646a684a51baa1e0418e87051abe1d842d28d1f051e3b0c6b785e900162bc42a1808b08aa045c0428f3b0cd63bac66286f5106236ac055850301b634fc35f82910fce224c6588463013a33d42e640db90aa0f5468483148157267c72e877c8117271c5638593025d02163358543046e3bac1d88d5f0ec2169468f8d4d094a1c1466286f50622182476188310f0236ac28d8a0f010a0b1c08380ab15aa0a3c0778369014e397447a85d1104a11f43f18bef1436285c5018acd0a4a022c0c1853106fe2e544ab86bd000608ac0998e710efa036c66d86410b3e1a543ab89ab0eee1b9a06dc3df198a118c04e85d30cb211dc1bd842106c617c40b58563090e13dc1988642813b3314231820480172c9428d83df0622002c5798aef0961002e0048b650b3202ec005871d164a146c188826308aa0c546c883b9086614ec056806100c604b4586408b88fa027c4cf8eaf046a082419687e8810b02bc30b400b80122c9428d831110621e046bb8d570b322d9416380bb00162bcc5778c130b1617ec056808500c2018c44e8b0d06520142005c61f09ea15b2004c06500ce20c43c086d300161bd469b8cf1139a0024033800b10621e0467881a10e361c64524863501163abc4c88a370ccd022e0328067001634e458f8c1910aa33c40d0890d0002051c1e985370b6e3314045809d1e7635342528dd519b603343828d5f0d2e169468f8701022e36ac2998c4b051e1b4c38e82630a7606b4795878115a2138c5f788310dea27343f38d37014e3bac0938e5d01b50026590899111a2002438c890d0c6a2184333891d0989002659088d113221f7c00488310f021a3440e87a90f560c7c5418951045d022e0328067001613dc69c8b1f022e20c43c086f5139a1f9c66d8ad109c630646a68dab1abe37542318cb1011609b40ad8d0904450276033800b1a722c7c0a383d303421c742438cf10e3218d438d8a49013a13dc5568a630ca634dc0538d39163e20c43c08a3707622dec06c8aa08343019c00588310f021bd44e687ad0d19051e41887810dea27346788d3700121b4c11b85430b8216e40c18635121a2cf42c284d710ee24a4263400b80ce1e040d0871b0e32292417580651abe019c3808dab1baa30640d08b25092a0f7c38e8e5d0e361c645248eeb0da63534418878100162c9424a83df05ae2bcc4ad82e105be21ea005cf2b155a298c2438537013a143c2a681ad0256197c2db831d0e1233143b08b1f19b614cc2d28d991896002c75781471615002e6af8dab0016153c3b98cc5164a171479e80db08c6051c1828ad485d72c844c8834d0c6a051c33342d780ce06843c0871b0e322c9424a83df0e3a2924243854d09ee197c28d831516ca0c440a380ad080226240428afc840b39743fc41a180ce1e04418868d0f5a16744e641478b3a24dc49c882481b717bc43c82350d1218a421a874680cf1e040328147163e190441a892f05d626441e9848700ce036c0d08af30f3630cc488880b0632278431a865f0bbe1efc16b41a1828e2c7c0b7897881b714840b788350c8224bc24383d3062213dc0d0862d08de08143cd8c33063211a44f0863501b61ebc198845c80cf2c7c0b788350c8224bc24383d3132226bc4688b0b07122354609895b121606844888b25093e2b4c34685f315ce2bb4154881300ce1bac3664319909a31a2180cc3313c20fea175c147163e2c841e984f702de0c444f641a1929e067c28c416f87a620d401785370f75051e18c8719028e1e2c31a871b1002200c0b78991041226020b7c1470f1a09d4590414780ca0c643878d4d0e321c6c38e8301014a148476181171abe37541d8885505d60f4c0148d91090e06b463a809d0a7214ec5908ead063a315477582090ec23314738832d19b6123410a8d1f095a0dd42578567029e051c0b781c31e76079c0f68c411e560f742098b890df206844ca896b172a1c2c63b849b06f610841b185f11e9a28ec6c38ceb1cba1df21bac1ad07a6103a196c9910c820fec4c286850f5d0c76066863d19b50c6618c8aef15e625e218cc31d0f4a20c43cd831d065a0c6432387890412317c43086df11210c76418868d0f7e20c43cd888f065a0c641ba83d309ba189418e831b0a5e218436f88908a5f2cf41e387fc89bb1e6c08a840e86eb0c042d9432d8a422c84188832d15e62bbc2e5432d86ea20c4590879b022a09d218cc30106220c6405285211062215415c83b10c1a0bac33f8909028e289c26e8aef065913763cd861f018e29ca1bacb21108e2c92180c6731642264446883d3090e0c0438c870f06ea0b8c44c86351216160459e87af01b60e2448e899a86eb0c0438e83d30ce62c844688991013a06b44c084dd0ccd0c0603288310ce600a4004848707a62c84468899106022bcc5e58ae70b460dd4171889b11321c4c62f8c9b0d1a2b4c40986cd0de218d41e285df04be0b5c08e87e086eb19cc1808af315de2c8442a88d11322199c1d983748603))) (q (q (ReplayFast.packedGroup 6 0x2b1c24a8b2480f7032412440678172276a031cac7164a2b241638a7914fe34fc004808904da018c26d84d109762d6c5b08b6d07060174609406381120b1c61587a100ba00bc609405d85c615cc06380e680a331b409d81e880170f4c4cb400980ba019c3808dd500a2312c0328c19015e002c59080090f0236ac08b806315e616dc6628533184a03ba031c3d3106214dc06d8b250e92214a02ec0670e0237540288c4b00ca30640578d4d0f0236ac6af8b1f19b205bc0668a0b025233142db850480a3002c590878101562c7c612805115e603ba028c05d1e76019403380ab163e0024005807b00a210c441887810b3a17e40b78c191a9a12946ea8cd9019a1c146af86970b4a347c147864107a63cac7568b211d8614dc2868813103a39c42ec8995188225ac2a98eeb172a31dc24d837b08420d8c2f886c10c0e26ac2cf8b8d0a8101760058b2101562c7c6128781020e02ac58f878102de121c1e986570b46067c4fd40518f0205bc5908c25020e2c945b284370b3202ec163851b090e0f4c3c086570b4614dc05b819f0aee159c2b481751aae0184031805d09ce05ec1b4805109e20ea41d283a0820f2bcc077c3010c3d02ae00483b100ca019c42a807b00163ab43c08d5f1baa02ac0778af3063a3bac3b085a51a3e31b438681071e76397404f8127172a39c436e41279dd601ec795800b1d5a01940338c191a9a12946ea878115e60c743828d5f0ec2169468f828f00123b0c04f85eb171200bc5908c7709360dec21083630be23d3451d84571b0e05843858ceb1ce21df2083c07b00ca30640ad8c6d09f209b4004859d090e0f4c418851b058e291417e824f0ace1c9c55f854d03e6303a077c0ab00ce21541e988310f02168c29b85670d1a1d241a540db914a02da055c06500ce306403d84871e56002c75680091d86353425287811abe3754592859916ca229405d8eeb016e2bcc01785390a760c743b087050b4a347c1478e5d013e17ac5c4872504da056c0558b94816f121c2d1872712c902ae6c0896a811717c433685f680f7002c0328067183235343c087011b56357c6ea84b50116331404c887500f602bc6258129022e14cc386885502de036c57983da80f7375403380651abe002c25a808b198a14242d28d1f1832353425280990e0a2c840048781051e02ac58f816f00f62bcc578810680f720c43c0859d0bf2190424383d302822c84436823713223ab476186570b4614dc286819f1222159c4098aed016e17647388c4100f6356c2d0812714aa111452e8f3b0e4e146c2b48a1700c21afc15a8b0d0cca073a03dc543164221b425a8237132220c43c088fb077a082403d81af1292131416487a90d7e23d469f8abd142a287c4ac8d5c816f2c945b283fd09cd02ae00483b100ce002c3c080ef15e62bc429d8539183212d42438b21132220c40558543077a0824000894904da1c340ad87fd0f66093c48488f5016e070c05381ec81570194033800b01de2bcc06d8cdb00120ec43c08af101563bac29d8539005e045c60c8d4d094a375425a808b198a02643828d5f0a12169468f828f090e05047568b211d8636ac5928f3d16ca146c16388a50802100c383836f08c624240e18e5d0d52079c34485eb0a0503be033878110620f4c29b868d10aa00240058b2101de168c66585670695049e41887810dfa3bac398410782fa30cc44c8c6881df2c944528c1305be24246c840db896a2c843c0817d1866236419640ab96422adc43684b513220a5c49e85e711b21a6c14a8c1c811735dc2da890c8017019c3c0800b010a2bcc5778bcb07a622a469f86bf0f5a1432042c00b00121824761806500ce30646a684a510621e043808dab1abe375422a831d198a1d8438288750b4a347c0428b1f0252190430f84311866312c10d872d051e207437e80ab00ce1e0403288310016021458f84310c82086c396881d0dfa30646a684a51baa0c743828d5f0ec2169468f870108aa33146d588750252312c147891118662bc400483110c123b0c335808b07aa3bac14f8eaf1ce2310417a8d090b92397479d854481573cac1e9809d0a6e3bac14f8eaf18822e2473889950a622e540388ecb19d639743be408580ce019422a8cc50016002418887011b56375408b83b1010a0f4c27b83d5015603bc0328c19090e115441887810c8230cc39682771222207414f81430242055c0a780db077d03be66d8533189601940338c191a9a12946ea8781063a1c146af87610b4a347c147800b010a027424383d31e563bac00483b1022e115466283110c123b0c6d580ef03ee28f40dd81d71ce21ae467389571ade118c35f84f31a7e0d946238f3a81df002c042809d07aa3cac775885504c603bc0328067183235342528dd50f020c743828d5f0ec2169468f828f022e115466286f50012182476188311b5634fc28d86230a2e1afc1488f3b014e1f9c44981271962118c2f785251712221c1bd842106c617c463b8b950a62267c72e823481df342418a40db88523142055c7811166224c69f87e70d7d02761e98831005e14dc1ac408580ca019c60c8855022e35346af8455198a21d43c0831d15e2002c18882630e0236ac6ea82370a86022c04280af18960e3c2998cdd0cfe19043278d711ae607bc65884fd09c20a7c0fa83930f0d0216033800b0f02019457885430116) (ReplayFast.packedGroup 6 0x24c4e989d504da2cf44878228812f01f41ec8aef10621e54013809707b22bbc4e989d5167a14dc4024097964a12542398beb15e201fc5314093804e1e54577807d005e2bc403f801f003602dc592407f912a23bc2a5407d815a023c57780270f2a1b9457880970e3209b40aa807d17ae0604049821704b21afc2c9807f0e65025e3ca8aef15e202b404780270dca20c4346826f159e0604049809707f2164c3778cbf02ba085c2b7828c815b2bbc3ca802700121aec578873511da23bc2c987c3121a1e0a04bc35900fd024e05c80b5042d01fe26c84c913b501de05a80650172141c10b40698196198a033c26d02aa085c12c86be80bf02f408340558302055421380b9042d009e03388311abe2b1c59285c515de375402f8eeb00aa2b2416380271d863cf45f28d3f00d22c9416384950a9a1f3458f83b112c20df2034cb211d5a15ec39f88db1b2e3cac50385110d5612542a68029079615444b087cd160636ac2288cdb198a39745588a67154e180c2a7845317be3664256864880cf017c563851f164901865928acf087205640418663079e019a02fcaef00aa2b1c5928ac9058e009c5f28d3f05c200a41e58a2b0dee017c2bd8b2115e201a447688ef185205f40304069958e2b244188be500aa009c2bd8b21164a0b1c69f8693140e311405387b50b5d017e16f805f00ee01545638b2517ca01fc65780971cba37546cb80691abe1aac2a78ac700ee2b240148dab164a34fc1e585d5086e0b8c03f8b23198a1d340858d1f095a281c5f2855102560b7c24a805f0b8a3cac77582c7004e3b0c79e821319822c7c66d853f04de15ac30180930d461cf45908ead0c91025e2ca848704da0f3448480371449024e58f8083014203e4381836b0082322a034cac7164a34fc56483cb0baa10dc515805f00aa0b1c5f2816d0e4e01a401e821300c22c82034c0830ffe068c04b8717195d01860498b1e80bf2b1c5648d3f00fe018202ec4a305c60b1c0ad8a8700ba0efc341840b054e04dc0938b2080bb022402f8ab900b9018659282c7015a01840348a0706d101fe46d8b21158e23bc4768b2515920b1c5f28d3f15e208442c98b1f078e024c393407780aa2b1c5928ac9058e009c5f28d3f110a2c8403f8077015a01a4049806115e22c7c1b486411866164c2b9407785be0154013888516422b1c5928ac9058e2f9469f8af101622f945788055004e22145908ac7011e0b841718b2515920b1c7388f3d1a7e01dc3208c330b261a4c4678a21140e2c8c4b38acf10563314393818b06e603f2058cb1f0126166c1e3859312ce1a4a03fc055004e2f9403f8169130e2bc447783bc81270ec40e9407784de09e202fc5f500de34b202acdd502522b1c69f8ac907b215440958a2b0dee29ec53b8b25058e39c40138f3d15862aec5f2807705c62c8c7758e5d198a20c407b8dd500ee397453b8a7b05c62c8c6628d3f158e2f9456480271ce204a41ec8551140e017c6af83950a9e142457880991dd60b7c2ea8a2b164a125453482c7018e19043228b1f0a7e22542b580290a02347c02a8b1f0ad62c941638ec3014203e41b58c450082322c5b58ead077e31f46df83e501bd015635183c7012602c459e82cf01de026c1df804105e60c0c2608055025a0e7c07140f78e5a227c5b1851313020cac487826f014e08fc5908eaf133216bc3ba829d0156336c66c856b01ee30dc035412d92ea1a040e140ef963e31140848c5d0082349a02fcb25058e3cf4077872700be03f43208b1f0ad602845a640fd9cba3bac6ea812b113e2d8c04b80a116423abc56a80ed163e336410980aa80ef2b1c69f83d914562c9453d8a7700ee281c0ec84d480ef34fc5638be515920f6453b8a7b1cba37540948551025628ac592849514d20b1c0138ec31abe3bac5038af109aa25841df8c7d07ca04b432086450c6601dc58f8cdb112a331411e80fd0d2e06c4553839506d63114280854f01022dac7568d1f1b7e037a096cac7164a125453b8be51062201413440df98b2037a094c3d9158e34fc2ea8ac7164a10da093c6e313222c7c4c986ec8217128445f8bdf09662fe2083c0cb042d03be592849707c60d42070cd971b32038412140eb8eca351a073caef0425018e27d88b519ba365c031887481571824761874d02e21d3c1d5854f10b631046a68547042a347c63385710efa02ac20e40df964a17147958f3d1cba1dcc6208b89110e0e4421083810be231dc5ca896b013e00a41f040db8112043c07240c9890e289205bc5070a5102ae085806380ca357a02cce5d013d010e35a87fc805b13e41934027958e2c9424a8a7914fe032401383b10ae6190458f40279a7e2b1c59282c7001202ac064802714f229ac53f8063005a0f7c592402d806e0b8c13680b700b200b431b80df03e2010c179402d806e09b402c802c80c72b1c0318b251a7e0f7c22840b7811e2ba4590848705a9016657d8512805b03ac02c804305e5009e1368b25084a055405b84b909b2198c1f3802d0196009c0e340c9958e2c9405dc02f182502de1018083084a12e456740ab958e34fc53e8a7917ca084c58f8599005e20c43878b4704de2bc4004870d14d629fc59280ab015a0b843938691078e024c59089bf132221846578d52815734fc5638a7900c62f941098b1f01562c9416383df180a0ec44b084508157)) (q (ReplayFast.packedGroup 6 0xb9e006840e85cb00341a742dd801a21ba16dc00d12f10b663a08b2685af2b6459342d5801a0e12167c00d0bc10a1e1438b26858b00342eb42bd8b062c9a15ac00d0a090ac62618b26807700ec59342ad875e2c9a155cadb164d0a7e00686ce853b00344f64299801a245a14bc00d0b190a5600684ea851f00345b7428d98222c9a144c8c3164d09fe0068c3a84f300343094277801a214a135c63b164d098e40f8b2684b318c45934249960a2c9a120ca5f164d08de00684b0846b0034305422b801a1392114c8ed164d089e4e98b26844b29bc593421b91de2c9a10ac8db164d08464e38b26841f2754593400b80162c9a102cb270f3e238c49841f9813203346628cdb01fe165a027c495058e1a0c02741f58c82236c5b1417b890e00dc0bd8119058224220ebc507152506be41985ff0fad05a655c8db4828b3b2c54e82af056104f66cb813d0efa36ac1f880a31a99049e5678caa822b10a415e40bb8bba051204ec1270685018642a842904be3424225402f89f20f4c2af8204801b00345928aef013900365778795017609b40fc81f511b613e428d883107a600244248991001a0f1c007820102a6157c10c8091040a1c3c487811501ce26fc3228b1f11322184470898912ea29c41d981af05922d9424a8061086e025a006c4f9005e05a40068203044905a627c802f041e004411284db03ea26440eb87951062212446d851b01760f4c0178001058a07a4243811b0996242c4c489bf07661bbc0b4857f12f9083e3ca87fd01ce166c58f4205833a07b20fcc79501760f4c017842d0406080402180e7163e0f542cd41f595de20c401780bb07a62c8421682010406010c38784f90622050c28d8795121e0d6406380e7163e0f4c0eb859d0aa21c441d881690ad6011c58341f38e520c8a0c9c8310d7e1f5c59280a70b7902ee418879515de21240f9819301760b8416f887a83272bbc3ca802703260b8c05d4193964219dc40f8289032507ce5778b25013907be4ce880f15d6261208ac79510620454577890e83db09b411441d795de0f4c01781d7164a045429b879503b320c440241d780122f6c05d87270059036606c8b1e83a7002420a41cf8efa028a0c9caa30325036608880d883732c945b2859902de146c16388bc835b15ac13680e483430f4c4cb85370f2e2014065830e830727ac4ec8cbc82f706f462b83fe82df12542a4416d9a7e12c4386867e82d31e54013882482af1e5c412414795de20d44248a4a8277006400f802116bd04e6243815b0d66269a099cd9705cd04c61ea87fc81ef2f3407b412f8a620f42069c0d30c7200e4064412d8e0604b410b407980f22ae4381812d8a161e5c3974129912a16c2093c13905dd044e4738b26820f2c8427e8311068503f61d882548147365c05140f98f2e1862065c0cb15de2c9c5798011002a19fc4ad849f091e1254592810715e6004400a8aef164e19fc4ad848f019603e45768ae7002e03f40ff86da820f31b40f484f90a6e2b4408e899708de1e5c41886f5045e26f4148883681fb2c8443688d7092a2c944688991093e004400a867f000233c456888310dea24342ae8c1b150a2d6443b811305d2047426f8615053219e207ccaf3002200545778b270cfe256c00b80011176253435a8d3f0f2e2e0c247849501f22c94678890c81f3127c41889c1092a2c943a584a719e21bd45fe85fd0fed032e5778b2715e6004400a867f12b6127c00b89fb0ace049c5778b270022005433f8af3002e159c2588d3f122627ec592895b093e00044c880fd129a1ad43cb886d01961ad40088015164e19fc4ad849f091e004400a8b270cfe005c2b3891313f612c469f8b25145e1d144a687971322000437a8d51104a0b24053875306620e0c1d983b1163e356c22c82091819032e0658011002a19fc24740cb8dea20c46a880f90d42122406540fd95de2c9c0048011002a19fc57980170ace12c469f89131b5627ec79d8b251d8639746cb895b093e2f2c5768ae71baa000475681290e3a2de45bb8d5f05aa1bd441886ab0eba08bc2a78591025a127c579891310622c9437a8755132212c469f8d5101fa041c51783c905b60b743a289d70e7625bc10481f9116d041e24f8831164a1bd4117827b16dd03f65928831045e1bd43aa80fd020e09ea096cf2b00a2214c5b78bf5052226f4395860717de35340578e71094a1df442d810b19d6310468f8ecb0cc21582094caef164e2bcc46a412796421ad46a882c91155041e542885916b103e637a80f90d7d03f659286f5132228bc16d82d905ba1d14417820f12d209fc31a40f989fe14d44188291078226f4155890d0e36212c27640cb844e1d5c13580ca81ef19f40e140ef80722b92070c09f01c221e2071c039115d03863478ca281bf06e415640d392aa18e2051cceb01461b82065c241115d02f606480dd137502d637487f10fb102c65908cd301da251414c87430a160e32056c8f101c1025e1818bc3077d024e593802707f1021659388ef0f3e1cca03fcb270f2a009c46d8aef0a9501f604b807d07b22bbc3ca802715e202b444a89c700fe0f14592808509561c9c0498c12815b0554283808f04da088c06989a6812f01f457788310f2a007c00d80970e3a201457886450aea225405b8b24812f01f41ec8aef10621e5400f8027012e00bc578850700fe) (ReplayFast.packedGroup 6 0x28f403d879717d6342434682c10e56303a051c22d04fd018e00a8ead04da002467580a303ee28f403140e9820e14fa02bc633104203e42df82b48017002c02b88210c4e03e429e82b480af002c1368009005a00ac637879710662e741098beb021100ae00a8b2113221904419834900562bcc07884610e2a1cdc403402b890e002463683d300a220cc320815b005a09b427c8277041a040408482eb033e00d401581690392015c074410991aa032c4844107801200b400a8b2107a62eec0c7830f05c6032a005cb1f19b6045c00a8b21007a1c3c1e980091baa0c740f4802d198a20c441086330b7e06445fa800b023a0c3a00ac08f002a00961368009040224d200ac01505c2067c012803d0e1e26444188107004a20c400a83c301e2215458f410784ea167418883d309f208d42d5828f05e634fc3468b2517ba08bc13d81f30eb903c6579878f1739005601283d30aca03c441a863f0e22005414f8af30f1e2e72078c711163e1c32012c009004a031c3198641163e27bc004820104060f4c047826d09f231b40f48a97030206fa072c39f15fa2f44152856b08520392012c025068a0c440838af309f2050c10081ff0f2e0f4c11a82c5052a145c1b3836106b62c940788b3b054a34244a08b1f008e15ac2148108820f0d144188100804b00241a281ff1b5613e41e983111baa0c644108cc50e9a365c25083ab1cba153c757826d1e563bac76186090286041c5798235058a0a5428b8f3b01e204ac012839d0736121c738817116a2113442d8c411712221c13785f118ee2e54298887918ce347c45f8bdf092236fc5f1820b080d05c61628f3b164a18247618cc50e9a00246cb84a10756153c1e98eaf19222f7c68f8773188206ec62588b5092205c44638cd9074e0baa0ddcf2b1dd62e243048ec3013e14c40dd4107868a20c4080402587a60a5411a851701e2023c13684f914ca041c5db8049054a0ddc684819f004a00ac5968ba081e30f4c004808f04da13e40ac8181042e169c1288485090203c21a2c00913dd0c6607c800913dd03c651180f085ff10fc21a8b20839f365c45a8611039d03c659080f1020d06ee5ca834b18ee28f40dd831885f71b8417e42f79b2e173c194877d0daa1b82178c42f084a08de17b82fa83a70f4c1478a05046d053e243845f029e14b20b0c46d04bd04de23a83ed04bd03ce091813705f1013e76b8ed913be05844b1801b0c5e03cc13785f118ee3cec1e58527009d022e795847f0936022c137413383a636ac6ea8e5d1dd639c476182b70efa3b2c3b88133153a29043fc40df8c82037c5d542b79b2e092c0e7422195e62eea0f0c99110da293447f84611651075e27e84d280d309b40aa8069037906560448d4482f3085c5c08220827707fc09d4135813e04d20bac99f0bc904b60ad826d16fe068a089cec30a62133a07fc3bd16b210ea05bc26d13ca279c52d89ba80f701ec687409583ee28f446440738bd6308409a406d82f205d2031c1e11b55017627d80ff19890166032807307962c8428389a70866108c05b826d02b6023c10b806f0102121c2208199195a0adc17f80590c3a044c1a2806d0f61016628f80651cba365c6a684a509420eac6ea854f00e62c84047826d118236ac1e5833f13de108c0eb8bdf1a3e1dcc15b80270a0e269c1cc8199090e04e416b8eaf06723bac79581e5006633140318c4b00b20cb45c4809503aa39c43ad805d172a1064195405d80ba2c9a04ac08f04da23046d58cc500c6312c0ad8507042e32045de82f10d12352c5ca86bf065501ce15b833904da056c4c88215012a06542ac8a590f2e009c397850b0a3e14a417181f51a0a01cc0638262812b0adc10a899106720d4428f82e303ea2c7c1b1810f012a04b21b1c2b70672147c0fa8b1f132208541718d050846121c24b87ff0822012c6ce43518e4e147a15bc06509f20adc016835086b3010c590412d8ed2260433380c70aa901ce032808900e604b40378b4886a3056c28f87fd02361a1a1a7c19903d909f60ff88d104fa2f14590434d84da00bc173831b0ff90d2e3be8ceb1d962a7443f8d290602222c358862104dd0cc65ca887f06550c6635c849b06310cae7958b251e7a1714195432d9d5e2c84304813483af36fc533820b03ad0bc66cb8be30cde1fba0ecc9ef0f2e0762153c831083509c61d983b115ea260a0dfc26d054a0a9c1d681bf077d021e59084ab0aca021c1d642579baa312a0f0c1ff04ad059e60481670afa20220c3cb21011e09c40c3839d068505965ac8212818709b40f08d20810f080c0b280c3010e13f404e82f08657221c361826e863317c413741d383a600242c442f58012105462d426f86320bd41c840e584de1974072400d90fe0034385407987be0034475407380e601e20b6c027001a05b2094c02702522c9a129cb3d04a5037e0d380de828f051c59342b393960aca194c51506390c9e188898d164d0c8e27c8b43164d021619c808485030a0424c40ad9b2e02b218fc8bf07d2217a18ecd5f154e180a18cc421070200341b1400b801a002a0fac1f5164d01f603e8b26834300340d04027804e2c9a182c00d0e490c06006854481cf039c59342fd801a140a17ac00d06f50bce00685fa85970b2c5934071801a01c2176c3f7164d0a6e006829a85d700343f24275801a09d2174c00d09cd)))) (q (q (q (ReplayFast.packedGroup 6 0xbe46078899061a171c4ba404780e23cec0b782c7008d01c672e8ec300123bac1a589ef1d59018e592816f058e1254023405784da00c2023c2e3012e20ba021c83107621c34005820117d609b40b78b250062040447f8b3d0002097a018c15b02f5001602883b1004a002438684f9001600143cb820104da00c4087809b00ae25c46848d6d0ace34fc16084091086064a018c00517d608042ce883107621c341e9800b077e0aec02d886d132203f400880470d4e00c43fe82f9093e14dc09b812506061d7439488ae800b16741d88e71004a1c341e984f900160ad44368991000a00240ca4005877e0aec01883c7001e005c0a98063009a012c00289090192005401c82e30086191c38d8446800b00144c888310e1e09342d4875f04120cd43b389f304a622644c4835f12ea0c0c19785c3119a14ac4da406381e60be409f8487082d00c615d83b10e1a002c393805b0022031402386a70ffa0be42358a4d0606038c018405b9ada0a8c1d64057818a2e3a028c2b90e1a00240ff826d10aa1b2c637404f9e760bf2021c00b00121ff448483c70402032410480b71a0100be75682fa8057099407640258c8220d401281010056003415a402b8012009438782730c8220d40808b010e1a13e40058b21011e041418880790e7a075c18a8409164a0394526863f06821bd40b2835306aa0b34393872901fa303a012c64100121c3427c826d02b6121c012870d090e056c0158199093a012c1d88855038606a40e68d090df500ae320870d00560b8c16f872716c624241e388d911ba034a015c00902b61c344c8864104da0ec40bd88551ce220d41e984f9005600240ad826d106a19041e984f90f2e07fc1008d09109220142b380011582081c4f081b90bfe0d5c6b288f4805731bc00a89091222000418d82b9059e2b0469f8c810b3a1e4c3c887d30d0a2822012cb21011e12ac0ec8311042e1ff438e8143054a046405f8075077d005600482b50a7214ec4f78ead032a09b46378d4d094a365c25083ab090e056c6ea83d30016050427c8ec31dd602f40e1821f1cba33140f380ed0a9e026442d83b9117e310479d8d1f0602040c29080a28017002427c826d001600b41e9802f03d20d643fe811d0236032c07d801519b633643208bbb009e20d41d881a10f2e12fc4888c2b03d90056004800b005a09b4017835907a607a43fe80fb0236032c000811d090e13e4027879700ae013c3cb800900160f4c0f4802d04da00bc3fe80fb0236032c08e835909f2009400a87cd044212fc320871d00550056004800b005a0f4c1a6883104da00bc1ac899103d20aa463680510086056c27c8797002a23442ce83b1139a05ec4218c810d06085c5928091094e24a43a14015804a12fc29c853b00160024016826d005e1ff41e981e90236032c3cb8af1015e045c07d8001023a0d6402884f91d861dac22d805b1e563bac004800b005a09b401783591a9a12946cb84a1075637541e98e5d0a9e03d445f8d1f0ee6010c756809f00e62e241a680151abe36ac3198cc5030a1a2417f8ecb172a018c045405b8bda2f4c0154057963e19043458bbb02fa2f4c48588dd03da12fc3bc8c2a809f0024005802d07a609b401787fd03d2046c2438c6d00a2056c27c82b5032a01ec0f6803718ae11ac0de805b112d00ae4f081ed103630aa012c009001600b4136802f06b235342528d9709420eac6ea83d31cba153c07a88bf1a3e1dcc0218ead015e027c03987fd03d2046c0658015069a1e5c08b88311abe004408e848718da01440ad84f91dd60ba40b6890b164a3cec35f8b030dea11144218cc503a61f4411789bd15aa1b2460b80cf0cd21a2449d8ec305f90056004800b005a0f4c136802f03d21ff407d811b002a03f458f4015801213e400583d3069e056c1368089042e01bc040805118da108c03d802d005e0d640f487fd01f6046c065811d17760db425f894a801b20d431f80f08017002c72e80151d5a2c84136800909f23cac6cb8eeb07a6015c662874d094237540128ec3005613a409d82db02be0b540768af3007a281c04c88bf1ce20c7c68f877d08fa027c67583f30eb63b2c5c4800d172a01c479d8c7d02de11c40fd8726801b3cac7758b891d5a027c014800909f213a4136813b01da0b6c7618b210efa1d6c6758b95001a31dc76b8ed9009e126c4b181d104de2d4c2f840638012365c77581a5153a0abc254402b802a2c84418805704da002401680630c8218fc01580f118de2fac084810080c7002400a8b21007a1c8402b8cc50132357c6d58dd51cba3ab429f80631ce20ada031c015164200f40048d9700ae33146af853f1e563bac3a684a1075639746ea854f013222fc68f87731d5a002c04f807317121c8401282ff172a022c099832a804b37540048d9700ae33143a684a107a6002c72e80151d5a2c8413684f91e563bac37f8e71007a1df46af80990e421c3c07488bf063e23c4121809f026a2e2403182ff172a022c0d2802507a609b400484f903fe148416d829d05aa088418d8b1f121221540ad80a318dd00966d588310b3a33f401288311e56063c30283050c96129a012cb1f0762056c0288c6d01f200245c28a67002a2c8441888d107a6264413684f9005a056c0838051163e0efc307803718160244012821902c22bec39380cb020103e642a8c730ff2) (ReplayFast.packedGroup 6 0x86694888b0d8e09ba002c043164a0f7c001802304da000c0218b25092a0f7c4c888d11062031c31986410c8e191458f859d0762166428d82c7000a011c585866705e20954609816f0c9618d40108089021e026c06d853916aa27341e38c810182054403683a30741008e011800311a2264402789af163e294c023404f96160e2460940478b3a002438683df0006002c49c8937123e20943cb879116b20b744b480010e76024428581608087000c6788ad101be2c7c42a870d0071008e24a88d100162bcc0118d5912b602ec39d891f161500e633f800300161704678890d15a223444188039005e191c59e8b5901fe0f1c0c189290e221cea01cc025061d00c6662862b0c662434017ca530bd900ae6cb88b504ae092c6df8dc1138627143fa402585be032a001c00315e60ad40018af304062fac084402395e6177200fc19b036a19142f640158012365c6a684a50942336c00688bf1baa347a006c0cd083e03d2001c003003e005458f8641106a040400682b4802b007c0048d970006336436884a1163e20d43208dd509f23534136802d02b603d44c88e71063e005418d82df0342008c004802d090e056c1368a910062244432582708047008c0448195042e12fc68340239baa000c66c8d4d163e190441a8009005a007c4c88e7101ea365c36884a1063e005416f83d3063626a46af8a0b002e004402d8ad5049613e414e8dab19fa008c75688b5117e347c72e8c67061201cc0d085390a7600042438be3077e31cc37080250e3a24442f68797179200e4034402582b6002c0a08ec31dd6070c1dc81e7009d00560118ead1baa00246cb86d10942353407a88bf1a3e121c0ad802d04da0f4c005814109f23b0c77587fd1212003c100855f126a2dd40648119038602f410f80ed1cba035c63e81cd198a33bc620831d002a0c041718f3b11be0a62011c009005a12ac098401f80062c7c320800909f22c840478311003e2c841888003163e20d432084f900162c0431f8101121e01e440a882302ca0b3c11d864b164a272469f8409131e10c437a82ef0bc628841698750803f09b4016815b090e12ac0ec82170ffa1c7435b82a50232322c1a04003801213e4386802f001605040128cdb0da200246cb84a1075601446d58003170a2f7c6ea8d1f0aae12b47388023007a045c41881cb198a0c746b7833b18e613cc67a85e51dd60fbc0898b950d7a0f4c00288ff0056007c79d88871abe14fc06689b904de17c4694804307aa3ab4099404380a220c4001802300160f4c00288ff0056007c79d8eeb07de39c46ea8dab0012365c0128cdb0da212845c28bdf1a3e00f408b81cb198a0c746b7833b18e613cc67a8113172a05041d58557095a179435e888704de17c4694826d1abe14fc06689b900861c34100825e8087075c7568132805f2c8404783d502c1007e0048159003e006c38683d309f20b1c3418bfb02c602e42cd866300022cf4080402b84da146c79d8d3f004a336c36880091b2e12841d580511b56000c5c28bdf1baa347c2ab84ad1ce2008c01e81171062072c662831d1ade0cec63984f319ea17946af853f019a1c3c1e980050036002c0a084f91d863bac0158797024a1afc40a88231a66161c047802e8057002c0a08eeb07de39c40048b851baa31cc67a8113172a1af428d8f3b110e0f4c00289b903ae3ab413785f1026634a2011c3d3000600140128cdb0da200246cb84a1075601446d58b8517be375468f8557095a05644dc8023003e0fbc2ce88311ce2045c005814109f23b0c7758d4d0ffe09b424380f51abe22d45058c4b19fa35bc6398cf509e617940898b950d7a00ac42a848704da0f4c00281590046007c00d83b10e1a146c24a8683080a058c5a0872712e20a6c38e844f014e1e5c2158a170fa100ae79d8887008e145c015848707a6002427c871d0a6e12fc10f402b805634fc418800b0f2e2fac25f8849100a0a4422286a10c8a0a2a015c2b500d2075c56786630a720374756802b1cba3314370826f096e0514021404790aa121c004826d000605641d8870d09f2011c3cb820117d6342402b897100021c7438c890d13c2029c0e18b3d06ae017a02bc855090e002413680030046007c3ff83d3000a0564028859d10620ec438684f900161e5c1008d09109220146b6897100020b043228b3d0552029c60788fb12da30740c181eb13d234cc57481bd12f603ba023c009043e0b3c18d8908808705ac2f84005964a146c2a8400387621c340028057000a007400c83b100162934031803d0e1e0014021800310620ec401283d309f2002c0238ed709de1abc33482e50ec6036452a8a57018e059a023c0511062001401e800b1dd6000c7388dd51b5600740048d97004a336c3688d5f0216347c08b81cb198a0c746b78a3d1cba1df44cf812f172a1284066831f02ea293402180190762011c02888310b3a001401e800b147a39c46ea8dab003a00246cb802519b61b446af810b1a3e045c0e58cc5063a35bc25080cd063e39743be8175132221b452684610676010c020801907622e4424a80711e761e4c325807b1baa002c0a08ec31dd634fc3e383151b823ab4639887905f501ee47d8347105d01c60058051076200140b78b2511fe00f4387804300821674418802509f2243c27a8b3d01b2219405387d11a7e2b3455e82cf06ba)) (q (ReplayFast.packedGroup 6 0x194590808f04da019c019809500da00340138005013200c4590819904da224c003808104b6023403a81870736124c01a810f0c9a224c037808104ba00c40478283076a313c5928085009628e201acbcd01ee19f40e0814d041611e401a80d113fe262a033c3bf00ee05540c082d117ae019a04ec0651642023c0cc826d067e2964243815b0a0e24540a18579195a0e741cd891b076e2cec07b849307ea0ed423d818d116502560328b21011e09b4006802700b2108c4f7815b0a0e2304592821700e2320435f4071800a04e401d8070810b20cc0068027000a06bc22487d90e462a6c379802310e62822019c06504da00340138005163e00cc0068027000a00b405783d9050900ce590808f00660054042809900060f64285834f02b6230442181ae8067019458f883304da0034013808f012a01640ad850711822c9479d8dd5042e24ac01980050016294c04540339d5e028c032826d067e2c7c35289ef00a633640f28eeb1cba001403880331ce233146c3809c812b003401380050132028c58f401f801a024c00f8af1012902260448a4f025a1e5c19140b983fa16b4041814b075901060208dae816f0eb40c589f68003000438782ec8163000410240af800207d2055c001041d01f6000807c810b0004042407f800201fa052c0010251028e0008146804f0004013409d800202aa04dc00101cd0266000854a812f0004165409580020c2a049c001072d022e0008306810f000416c407b80020b5a03cc001050d01c600082bc80db000434e406980022d2a031c0010125018600082b08077000401d405f80020ab202dc0010555015e000893080ab0004146405380020a22028c00108862c9a027c00104d5011e00082628087000412c403980020922018c0010c3900be0008240805b00043564025800228fa011c001045100860008226802f000411240158002086a006c0010b1d002e000821480130004108400580020ce2001c72f00030024000802500062424016400380022bcc6c840018006005c0028b21001212ac1368015043a080c12f800516420c5c1f580010012023c136801502f205540ae821d0f2e000c00b883100162fac5e0856b001a06cc38c838b0fda13d45928841035612540db8c30801b00040048005164209b400a821d0f2e2bc4001800d14922cf41de872319e2008c592401580060014590800d002a23a43228cf10e46008c5924015800a2c8400484ab0006005c42a8565001a09b400a80c70c66191c62880211642002425580010e1a097a010c2a7077a2d6464086ef00420fac16f8bc08043002425588550aca13f40308d09014e0b3c69f8824802b000c00b8855000a00240108003002e0014590800d034e226c45c8bb9073e0052010c0210002239444c861b010d008648685ec802f2c7c4d7864103aa12f447288e9040d00560048b210956023c27e826d00061b640b980350aca021c1a1809d0002049c640879715e20a9a006c009095613f413681ff04fa08740ea823104662c7c167831700c10016002800317762c7c42a80090956159404784fd11a209b40068b2507be12543288831031200543cb820317d63424161875315ee2f0419b81f10db2177425f805504ce0efc0d686f709ea27342c081b7108500560068b25000a0f7c16e400d800a000c5dd8b1f10aa0024255856509fa09b400a81ff001a087200ac00315a21bd4418800b0b8200145dd8b1f10aa00242558565011e13f4468826d19e2243401780c70c66191c59e8c5111f62d6415380ff05262034053815d161201840bc8beb07d62f04640400d84660b3a002c0091b2e000c5dd8cdb0da2128400688bf163e045c73888d11cba002c7758ead000a2c942e08021172a00540218dd51a3e319c43c82ff19d6370c3be8031063900567758021172a000c0058005164a17047568bbb19b6003458f81171ce2234472e80091b5633c448681e11a9a005401c82ff1baa005c01740399ce2397463388790d521a3c0048d971b5622d412b402180423ab40048d9700062eec66d86d109420eac72e800d117e215c58f8e710072010c6ea885b1a3e27e40394039800a2c9475680091b2e000c5dd8cdb0da212841d58e5d001a22fc42b8e71001636ac67888b503c200543b98c6700e6375418440219dd621fc001800b000a2c942e08f3b1d5a2eec58f811710aa336c73888d11cba00240108dd50072011c001800b000a2c94004802d02b613e45dd8b1f10da2344140812d13662ba44ec89e30dea2b44116867b00a62f54127827905921c9c29c82bf15ed011e6d58cf1121a07840178d4d002d00e600186ff1dd62a74004802d07a613e4592800b10da26444688ecb00720b9c0ff812d0636024457486fb0cea27644f186f70ce2248c3a840178c6633145de82f6800b000c5dd80170c8e031c24a83df00122c7c42a800b10da234400281ff050214745ed804f01062ba439383ad0586142c57b800104562cf45ac8539057e011c233838a809f00240ff826d1375011e24a8b1f145210bc11e823f087a2dc2021c00903fe002c436899111a209b40fb8a3d012a02c4337850b0112257c4a3873a802f000c5dd8b1f132223443918a53008e000c58f8bdb11a226441dd83df0e1a029400b859a80470f7c00182dd127224dc2ce8156802f07fc0058011002e0c6c14b89dd11a5) (ReplayFast.packedGroup 5 0x6c42838eaf000a1404013883100fa212400c80c70c66314400d831303160c9c38f814f0642117a00dc26d002a2c7c5908c511062009c03d8507011e00140a18049077e224c12e86bf0faa1f6459286ef189e009449c81ee8033001400388311222357c34c8857004e36ac1368eeb1baa201440588491a3e1c643b9802500c6000c04c83d90f7e07b410b802b07ca210c05a86a90efa04d45f786bf19d60bfc19840159642141c0478eaf000e357c0028641106a3bac00a8d4d04da056c03d84a5122239740298ec30c12375440580a300ba1d3c34c854f0032140401380631a3e000c04c83d90ee61efc0f68c41042e0f9442180b517de1b5c35f85310661006609680290f7e015a00ac641000a00ba003c423000e00f4590807d00ca0054283808f00322c7c1d8804b004e0014136815b034601c410b856b077e01bc3628739018e00e200cc007001a026a00ac007001a005404d8b1e802b001c0068027000a026400a8023120e006459282b3009e009401c824d0036001c006809a803701341d8805b14710066003800d004e001404c801500461a7c03f8b2100da003401380050132001c00c83c71062013c487401995f20b7c214801c800f00340138005000e190458f801900360264036803101390076136838700fa2d141d885228037019413680070c822c7c31980c700322c84628808f0332009c19f848702b6141c4f78cad042e0714038890303c6246c2b5806b00de29b45a44019800e1914323800500fe022c02c8b24800f00340138005000e00b402383d905c60a12003c00d004e001404a8099002a001c28580a5001a00145784007806602540068027000a02640188b21033209b4003803701d6044401f80c30912120c245814d076200d400e80051642023c03383b11a8e00fc088801b0032003406a849d10aa0c0c0d483ad01421cb4086865b1162052200ec037003a006c590808f04da0cf408a80fb023603f201ac8410ab610a2003c0330762001c0228065164200d404a806d001a009c00280990062023c019807d0af20efc5ab889304ba313c02f80851649019e4ce817680bf2c8444980750d8a047c214404580ca2c8401a8005012a01b40068027013200c4019837900be0a8409183b106e202841d68197008a11946ce403581660c92003c033012a01b40068027000a02640188b21011e001c1bc805f17a20a841a181870552048c1cd8035029a0ec41b880a104bd00d60068027000a0264018806d0ed60194047819904da2f5c10b817f006a077c5e68493076a06341b889190152029c13087f50fa900d60cc826d038e07142448d0105c603f2003c00d004e))) (q (q (ReplayFast.packedGroup 4 0x30ba001c3cb090e004c03f800b001a001401380030a16195400a81390256269c0038d5f003202bc5b18b1f19b6031c3198e5d0ad633140ed89cf03ba3ab46ea8d970a2206c445f8e711dd6347c18f8329013e01cc19882ff005204f200cc3cb090e004c03f800b001a001401380030a16195400a81390256269c0038831092a39c47758d5f1b2e14441348c2f03f213d42668dd50f9a22fc66281db1a3e0c7c58f8cdb0ad60ca44e781dd1d5a2654039833105fe00a416383b10dc236ac2dd8236802b004c01382f480273abc0038d5f000a005458f8cdb022e06c434b869900261c8472e8e71003233140ed85db10ae00746d58027001a250c2298d97015a173c3b98c6701c20cb400f8dd5039e0bfc7758025002a004c00c8005003a2c7c590800d00461c3c41884f500fa0ec4018801a804b0264198401f9642023c00a8b1f003a001400680230026250c387883109ea009c1d885070d7e016c06c801f000a09b40498061007635a200fc005004a007a011c00d000a2bc200ec01318322c842838c648033021c009c015163e21541d88b2107aa056c1368507011e00147388019025a07f401480b704460ccc00983d7033a091c0bd83bf03da025c03440199642023c00a8b1f04da21541d88e5d0c12001c6af8cdb1a9a282c03d815b0d2e) (ReplayFast.packedGroup 3 0x4c0058003164a02ac0108b3d0ef200640018b250156008459e800907b200540ad80050112121c009800b0036005400c8083000a004c0018b250156008459e800907b2056c136848702f62644387800700062c94009800b000a01541914007881a0aa400380170f9a201458f88390081006e00d80b9058200740028003164a0034191401d848a10343cb811d00860d5c053823906d1006e00280130016000c59280ab00422cf400483d913220efc09c805106450066002801300062c940558021167a0054096850b0162010a003c00b025a264452d4003892a004c0058005001a20c403180030126008459e8b631222)) (q (ReplayFast.packedGroup 2 0x4c005800500062c940008027001a20c4031807f01261afc19183d900422cf442181391222243c09040018026002c00280630032020c000801900062c94055802107b200540ad88f70012001a000c00f002221543fe8001163d00260488b3d090e004c005800513221c8c021807900aa24741ab4007800a) (ReplayFast.packedGroup 0 0x540ad826d090e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000088080000000000000000820048090000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000088080000000000000000820048090000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000088080000000000000000820048090000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 76, 79, 87, 90, 101, 107, 175, 183, 187, 205, 206, 219, 234] 0x40008006000088080000000000000000820048090000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

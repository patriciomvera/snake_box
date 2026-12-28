import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xba1642a845) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842f851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d459835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa15422815) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29847) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0xea1a432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4b81f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2d45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1101d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1662ac51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e22c456891)) (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1c61cc35863) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x10f195) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c668c9)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c53867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1101a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15429815) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16629c51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8bd)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c460881)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1131c5)) (.fork (leaf 0xd219c31847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3746688d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1a432863) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a472869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5702e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x106a0b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xea15422815) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10f1dd)) (.fork (leaf 0x1021f43a83d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10f1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429813) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c434831) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1de2fc588af) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1141a1) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1161a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c457831)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c470881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba15426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x10f1c5)) (.fork (leaf 0xee1a433863) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x19224444809) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0xd219431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5602c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba15422815) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43a86d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1642b847) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x115195) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21b42682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce18c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc578ab) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1622bc54831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b44682d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1131a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134838))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45689d)) (.fork (leaf 0x10218428821) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce31c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10e1d1)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d452835)) (.fork (leaf 0xf21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61ac2582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822c456831)) (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4888f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x20238460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1151c5)) (.fork (leaf 0xd219c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a631c61883)) (.fork (leaf 0xea19431825) (leaf 0x121892))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x110197) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5d03a)) (.fork (leaf 0x10d1a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844e899) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x10a163) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b45582d) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1be2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e22c457891)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x20220438861) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2c45782f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1161b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1de344678cb)) (.fork (leaf 0xf61bc3582b) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14045f585028947268c15f416582ca1d845bc448796ee0c1c1664485859a2dda241cb7113fe1b7a240c37b06ee0ada23ecb7502fe16041b4442986fe10a2237c309106a1d4c3a6446d82e609f2231c449088a0b7a22cc4470bbe10e222bcadb08a708245ba444f964a2b245a8444d80122b5459d8b5688832c7c59b8b148867257c61789628863292452582be885f25bc4b482f4885b1b8c5b8442b8dce2dc2214c37d056d109608d811d05bd10862f4841f814a09ca208cbdd1095103e13e8bcd04f1103624b8a4716f10fc61f983f1056d10261e783d505bd0ffe800901086d70dac73043fd86d6397a1fdc36b1cb90f2e1b58e5a878f0dac72c4323864635da1e2c3231ae90f0e1918d72877f0c8c6b843bb864635ba197c32f1ad10ee61978d66876f0cbc6b243b5865e358a1d9c32f1ac10cd619a8d4a87630cd46a4439f866a351a1cec3351a890e6e19a8d428733002c69d435986b233aa1c6c35919d10e1e1ac8ce687030d64672432d865a332a19dc33b19750dce19d8cb886930d246564329869232aa192cc9d064a0ca46474371864a322a02fcb6d00bd0dbe5b8804901d90db673a88ed1ced0dae72a80011cad0da61028b7486cf021c03f4365874a01a41d6436396e61f4c60587d086c30fa4222834f08790d2e661809319890cd669f83091a810cbe6ae8d5f030306045ba432b9a9a2f146a743279af235ec0e1c1c316e90c8e6b583151ad90c866958d291a022ef468140f981f2345a005ccef00160d341ac8d250642336c6758cfb00160d641968d250642349c6878d111a02340c67b8ce906c23362190cd1719a22ecc669400b86c60d941ac8ced069a337c1a58ccf0676330419a8323064e0cac19783210016403c8068c508017002c62f4321864231b2197c32f18ed0cae1958c84864f0c9c64a43238646329219ac33519650d966778cfe86c70d641a6832d1a2634546808d0319de33ec6758cdd06c3332c6618bab19890c961928c7905fa31ea192c32518f90d66670831119c50d36196834b19990cb61a68359065a0ca41928c9f194232646468c8f191231f40e88c7a86b30d24657434d867632f21a5c34b06920cd4658434b867632fa1a4cca7000632a219dccb5060632da19ac323065a328a191c3270646324a193c32b064e320a195c32f065631d2197c32f066a40348058c4e866b002c62e432f864231aa196c32306523242191c32706463202193c32b064e31ca195c32b065a402c8048c4c865b002c62d432b864231a2194c323064a31fa191c327064631c2193c327065240248038c4a8653002c62c43278642319a192c32318de0c9419390052006311a193c00b18a90c961908c6286470c8c1929007200a3122192c00b18ad0c8e632832196da3182005cb6918a500260048c0900150c760048c0700150c6e0048c0500150c660048c0300150c5e0048bf90015001e0048be1001500160028b99000d0c560028b97000d0c460028b95000d000e0028b93000d00060008b9100050c260008b8f00050c0e0008b8d00050bf60008b8b00050bd65b78b6b17090b7e5b68b6917050afe5b58b6f17010ade5b48b6d16fd0ad60058b6500110abe5aa800a855b2d4c00542ab968e002a154caeb00150a9e573800a854b2b8c00542a191fe001a146c8fb000d09c647c800684df23dc003426d9172000a135c8a9001509a6453800a84cf1e3400342538f16001a128c783000d09363a5800284971d0c00142498e82000a11dc73f000508e63618006846f1b0400342338d7e001a117c6bb000d08b6344800284071a1400342018d06001a0ffc67f000d07f633e800683f319e400341f38cee001a0efc675000d0776320800283ab18fc00141d38c7a000a0e8c63b0005073e0038639000907360038637000906d60038635000906b600386330009067e003863100090676003862f0009066e001862d0001066600186270001065e00186250001065600186230001064e30a80088323184c004418f8c2200220c6c60d0011062e3058008831317e400441878b3a00220c2c59b0011060e2cb800882e3121c004416b890a00220b4c4830011059e1b9800482af0dc4002414d86de00120a4c36d0009051e1b58004828b0da4002414386ce00120a0c365000904fe1b18004827b0d84002413b865e000209cc32d000104de195800082430ca4000411f864e0002089c3230001044618e8008821b0c6c004410386320022080c315001103fe0cf800481fb067400240fb83360012074c1990009038e0cb800481b3065400240d58326001205ec191000902ee0c780048173063400240b78292000205ac145000102ce0a08000816302f400240af81760012056c0b9000902ae05b8004812f02d4002407d8166001203dc0af000901e6056800480ef02ac002407580fa0002039c07b000101c603c800080df01dc002406d80ea0012035c073000901a6038800480cf01bc002406580da0012030c06b000900ce03480048063019c002402f80ca0012016c033000100ae0178000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1bf627e8b7a8a07140c5bd45a186321682103c20716e907ae0f58b728df707945b941e183c22dca378c1e716e507a60f48b728aa315445be454b8a962df22a7c54f16f915362a68b7c8ddf06045b78770863f0c243a64007800e0c7a2a9c55316f91bb65328b788dd7299c5bc46e78fa62dca372c7cd16e51b8e5348b788dbb0c745a846d994be2de2164c2c916ed0b2e1658b768daf21a45bb461990c62dda28cc85f16ed144e0048618873f144c28c8b86870f2de45618b2b0c390d261cf83871a6634d46958d2906420d241c38d331a521c6c695434996e2048c68b8d1b1a0e33bc1a44387870e1b5c36c838719de0d246848cf107021a341a5837306521a8c1b88c87173e322236cc3871a06341c67783488daf34046838cef06911b5618082ce8da72ddc43d85f483c7078c5b9438387060e1415b46d196f617b45bd817f06551b3e2808b728d9b2dd40de817906d11b2e5ba81730426083a363c495056d1b1600486030c311a8e3518c9a871b0e347ea46c3871a3f4a1c3c3871a410d2e1a58cc68d1b1a3466a46c1808a01bc1d346bf814e0c3413943d79d8e0f5c7644145874a05141d346bd800a0b7a35dce3b060a38e235cce091bce37ba35bcec712e23b2235acb7101da2edc07546b390e621822c1cadb0b062dea358c3ad173a0ea2357c34508291ab62f6809f04e51aae5be849f0d5316042a4420d841a2dd2353cb25163e2e222a4c55117de1522321cb79068a174c26445558bda09ca1ccc28104f50cd65bb81b305aa0b2a197c58903521552182c8a1060a2dda196cb7909221574264432b8b1a19720b2c2fd0c85058e0b1816516e50c9e2238443170d0c8e4f28c3880170cac3538323065e0cec6ad8335001633bc1938cf707320c84685400b87320c841968d0f1a46002c69e46a783723612195cd991b2e1a9c6c3832b1b111a9e19d8d5707720f141d8c1b91b050cee1d886a7070e348c19d832d1a211a9e69c83871a3e345c69b8d2b177e34a21c3c33b1a1a33bc1a4c32519e50cee192832719f10c961c386a70d520cec1a486a306491aa61a58cc88d4f1a3466b46a3992e19cc64c469d9c8e001c724469b9d06001474246979d22244c74945759e8628bc7a244f18aea13c45bc8fa7158e3ea22bacb731f4e15d47d444f19f4e14147d4438d871a3f445958fce871b13c45bc43599fe20c747f9434d9ff200247fd432d864e33f41ac868d069a336a193c38d064e0d2c19643278d1a33620dccd79037235e41938b770f3a35ea0dccb731af606e45be436d9cee0db45bd835f1ce91a56142808f04bd1a4e5ba85810d1e118c348c17504260832347cb75042e014c229468d99a202a4669468b9a5234ac39b873105e91a267608ed51dae3b1c7648ebb17e63aca343c08900fd1a161f483390839082632586de840b2dd410280bb04111a0e17a868186220b7a33fc35707060cc233ec91109ad19ee32987d48a471a7c42542a19f16148c7c6426f96f20a841378a628cf3192c3214677830202a4139467587ce0f7416f429184f609cc04f82df05220a2c5c34671808a0f9c1d3466f8bda1994335c6170cd3027c16f466582ee186a330cb2b16f1197e21a8141087519761ae84fa8c9f2dcc0d9856703c919263e78b728387070c3ce8b768c8b1c5417a4641875a0d945bc84cf0992055c07482de8c7f21fc1758b728c7b04fc16f463b8aae158c5c346398dca2dc231bcbad04c118d65b981a90c672dcc0ad821303d118c6141815b04c518be21282df008603da316c5cb050e097a315c17d04e518a6141814f04c5189e286850f05bd189606380c9056d188e25384a5056d08be384822f0e0d188620483a6858f0b1c1678bdf10d5187e2e084910b7118765308b788c370a0c13d461784e609e405e8615850a0b7a309c09101d9184616b82ef10c1183639987351711182e54e8a99152e2a6c17a872d0e5e2e22303cf8b153e3e322b0c25d174e0982282c56116f913fe5bd83550a1a14145e584fe8bf7284c50f8b888bf317a42dc440d881a152a14ccdfb053237f22fbc827105a2e22251c9a5094517d65bb8799107221822f8c90b057d178e2928a928bbb3f5c2f98fd88bb321ec43045d58ba610522c5cb7508ae162c2e7cbc9041516fe15e88648b7b36d46e445bb9bf60a246fe45b78e2e1c6429245b18b0216522a0c9ff0a8116ae1638b768a4f149c5c345a396ea083c5e584528b3f2a346178a908b3b15ec5c344db8496136a2cdc7990b331d543a6459796fa15245fe854c8b2b15245be45939f760c647de455b93fe156a225cf1508963c5a2c2cf8b1f1a2aa455582f4895f21ec5bb82ff095d15f67758efe8aef3d3c18b8f508a6b3f6c29a455b920e135a2a2c86516ed150648389e486370c6c7f2453586363f8a299ca99152e2e22292cb3b166e2e2228dca8f16f5145e4d184e08a032dc443d86e089f32cec44f8b5689ef2dec5458c45151d09c620c8be7083508de11b827089eb2dd42c4845289e73e2c2888f8c89e33f3c2ea8fd086373f7c18d8fe089cb27fc26b44e393fe241c26b44e1907620e415f44df8dbe2dc226ecb7110f61b7a26dc23b0f99083e1078b7489af28844f244cd92d625b45c444c191da2dea257cb7711220b32138c27105e90a3e6fd828f1bf912b64ae8c3312b512ae5b8887b09050b161628b768953) (ReplayFast.packedGroup 6 0x2a6c54e82f48fef07040d48b73038617623fac30505fe1cb23f9cb73042e01140f247f1975a106a3f7c27b176a09f22e7cb750b9e114a3f6c54b17aa154a363c4930d8d184e5b882e70c251fae17d830f170d1fa63ec87d1011a09c23f3cb7902c215c41a2864317f6131a3f2c3390e451f8e1ad87228fc305740f447df8b8a022420a47dd807a1f323edc89510da1cb23ecc213042e118a179c2db05e61cb23eac1790e211f4e5b9857102c207860f08bcf03c51f46109821705bd1f3e04884148f9b0d142b883a48f9724c449b861c8c1b0bfc16d81a5059d021605280850c191f1e5b98045042e1bc23e2cb7305ce1f0e0a981e2889f00ec0e286fe863b290c52282be81eb27f418e888b089d03be5b880f5175203ba3e0c55d06f2153a3dfcf6b1f011ef67b58f7c87973d7c79d83ca8f773c6479447b99de63c2a3dbcef31e091dee7668ee28ef33a8c75b469d9d463af234bc69d0d2d1db67008e148ed7380470d46838d0637aa3b2cdd71bd51d8e6eb8df087770eec6e441b98372369a3b0cd8d1b4d1d360dc8da0878f36346d043b586e61db4767437386da1dac75c436d86da0dcc1da83c71cd50db61b68ea486e71d2c1b987651c591d2e35987631c2d1ace35187611c051a8e341874d1bd91a0e341874b1bb11a0e1dd86a31b950eee1d983bb1b6d0ece0dc83b31b450d9e181801307e20d9a0dcc39b0372363a02cc1c116ee06a40e386b316e500d6007800d05fa0164240803480ff0c0c063808700fd11ee517847a8c130f9c4bb898107ba1a0a2cdc309148a20e42cd45939462235a278cae111a90ffe5a6877886272d2c4c340d78626035a031c60900c50c96192877a86970c9468d834b0b2634c21cdc32507360ffc68e438d89e20e323b7c76f07191dce27887728f6b1dbc3b947b39f123e623d8cf871f311ea67c48f968f4b3e1c7cb47a39eca3dda3d0cf651ee91e7e79983fc8f3b3c4c79247979e223c923cacf131e451e4e7888f228f233bac780478f9d863b623c6cec51db11e2e7628eda8f130f0c757469b8d363aba1b5ce2106d51e1e711836a8ecf388c3b347859bee382a3c1cdf91c191e066e88de28017002c6e1477f801637023bdcd1b07350c963bd832519e91dee6788d08869b3fa41a643c59fce0d321dccfe91fd90ec67f38fec86770cec6d54371867636a2005c33b001636b21a4c3711b210cee3bd83b1078a0ee41a4833b1ab11dee1b88d948eeb0dc46c9434d9fd60d3218dcfdd06350e367e6838c8ee73f2c1c646c39f921b0a3b8cfc70d8513c67d284f08edf3e8c278468d9f421a3232ccf9f0d1915de7ce865887fb3d041fe43fb9e7e0fea2bacf3d0aee15d47a445778aee3d523b6ceb50ed70db475043c39ce20f0a34dce7307850efe73783be876f39b41db46979cd20ed21b6c3c70d2e1a6c733836d1cf11a6e34d8e868d2f1a5c74a436b9c6a0daa3b3ce3706d50e76719839c8d7738c41ce43819c5e0e0234ece2b06e50f1e3b283c70d3a38a435d8e3c8d3b1a7472547659c261d8e6ff87619bd21d366ea874b9b8e1a8e6d983bb9b3e0ece0dc8d8a873734bc1a541b98b2606e41dd83b31aa234b41cd41b9837235f22c9cd1907ff33c4682432999120ca21accc8706510d361ff834d06b23fda1a6c34d1ffd0ffe1ff859306b23fd22c9c34d1ff913c62c98fb909e23eba2c9c5931f851a363468fb709e23eb2346c5931f81196632c8fb509e23eaa32cc5931f7d0ff61fe85751e990ff62bb8f5887f70fec2ba8f4a87f715dc7ab43cb879615d47a343cb8aee3d4a1e1c3c307960db474043cb8d363a3a1e1c6971d390efe1df83c306da39fa1e1c69b1d190efe34b8e9a876f0edc1df836d1cf90efe34d8e8a876f1a5c74c43b5876a0edc1b68e7a876f1a6c74443b58d2e3a5a1b5c36b076a1aec72243b58d3a394a1cec3fd073a1aec721439d8d3a39421c0c3fb07021aec72043818d3a393a1b9c3cb06e61aec71f43738d3a39321b8c37107860d246aa83b686e306e46c0434b86960efc1da839d1aa50d2e0dc8d7e86530e04346834b06e60ca41b886a2894319640248b70892f12845bd849714822de23a4cfb10b063eca367ca450eae20d418f463d9e6e11a479c433180020eb41b2863d066116fe18285be81430c0c050807e807f00ec01e803f0d9d052e18481bd02f2052a3a3c2d502c209823a2c303010a01fa33fc0010cfd1d0e42f8b768c6f0a0c0ad86370c6119e617e86788b330c242cc461b8606029403f460d860601fa305c1730c3513e654b8a990c1a182a0bdc309037605ec0a54009801213e2166cb7705ae0b322a4c54916f91a1e065830301460fb43434741887e2ec421c41e796e21b8460b842a83430c542878175042605740d041e596e607945e081e689b7136c5b9473f90c62dda05fc311017d13ee27d8b7a8e7b1f545b9473b86322bb239cca6316f11cde5458b7a8e6b2a4c5bd4733951a2dea398ca8916f5183e18e860e81e303c45b846df8dbe2dc2397c6e116e11cb64328b768e5721845bb444d943e1132392c18116de1dd2391c00106610c5e18b8a38899313245bc47118612052a244c31709111c3e181807e81d703ac5b840f581ea2dc2076c0ed16e103be0778b7081e703cc5b846ff85fa00d2105c20b16e90dd60028374899f133c5bc44c7898e2de2265c4cb16f1))) (q (q (ReplayFast.packedGroup 6 0x58c378487990e621e437d49878a8a0c1422949838806101c1d68365029a0b7c4bfc14f02962dd24bec08f083125e67598ed11da61adc74f87788fe311dc05384348d0b0fa419c87f10d091916389864492e70d145bc4971868a15741d2496f83c6036437d4967920e27fc4f2495f84b6038c12f4959867e0eb24aac3e906b61f924a7cb730aba2de43af8ac70dc9250e56383790a9924fe5bc855d0c8524ee5b98161007a24d60d881e282470c841cd81231a2d24ce3cd866d101524be182827a92030e8c5f783aa8f3f1e7c20948d9812224042e9879f97ea10523bec3eb0b8a10523bac31505e91d265028a0917110d263a48d9d16ea2dcc6c488a9069236946dc435986b21df23b7c3590edd18f631e879e8797236431e83ca8aef0d642bb45758c7a15d234bc7490ee90db6449869686531d24449832906da3af21dbc893076d1ace3a483290d66386a1dfc893077d1e26449878886e31d241b849258e920d220dcc3290e9206e219dc74906750dce3a4889306520dca341c74906521a0a351c74906521a8a1dac3290e92224c1da8ee28e9b0ca43a4874c8e971d24194874a92430ca43a486b31c290eee3a4832907750ece3a4832907650e6e3a4832907350c863a4832906411e0600587808f6b0d643da438d86b20e323b9c3590ee51a361ac868c8cb30d6432c47a391b21e8a3d0c8d90f410fee31e83fa87fb18f479a83fc923b23647b0491b91b23d8a48cca090db905f60be8710922f2ddc18082cc837f078c03381e8837706ec0df82b6922b07240e582b692172dcc2b881e3008e012c26f45538a9e2f5c2a9484f8b76381a426c84f109a0bd228dcb7b05ea1fe446f851a920b0f442448b8689832dcc16d81b303c50d7e1af84c0920703cc5cd80f08c932dcc39e8c1b0c911f4e1038bd5041d1d9e5b9804705ce1f4a304cec70c123b2234dc03b01d90e76449863d11b20d646f385bb0eca38143b58e1f073a1d9c1df869b1d561e3c75f857d1daa1e4c774879f1df61e8478687a51e3e1ed4797831b07f6235c7b185351ee21dc47c18f930cb1240604885d3082523fe695871b1a510d2e777844b069523f63fc8a3b0b3d23ee51d87f90dd523e65bb81c111ef0bfc16548f59f263e543038f7b1efd23ce5b9864b11121b92478cb770602031416448ef86521d241dd8d9c87a72ddc16d81b309090f461e883d3170d23b65be85670352153a474c08b050a098a309cb71008e119c30948e796ea0bfc471c17f0419238617f848491bb0d647c288bd0f661dcc32c88d586361dc429a88d68a3f2a7c28f8b7a8eff21ec0488b7080171d243bf88dd1b36236c46a800a91bb0dc400548db9152361a46ccb7d1eb6125c7ae47499a9a058c6a743598e922df2194c8d9065212841ac48d996e60d64025832891af3fbc1a648d586920cea2bfcb7b06ba15fc27d48cf960e2c04398405180a200dc37f432b86562dea466cab9156e0bd2230c46108d62e1a3f0c2130fc1209e455882705bd232e5178a1d087d20fe41f8b7891930d542228740824734ac0918d288e0f230430e41f38e1607cc383488596e21c5432a8885118f305439748c58e2e1c645c44885910a2dc2027c037009e1bfa461cb7703820c1c16248bf958a14162828b788e3f2dd402d8b750b1a05fc0df8368813300f437f40818132020238ec71f0e3a2e2207ec4fb0a060d5407e82de911b2ddc17f888c917b3e4c7ca84f31ef23dfa45dc3e7074522e66d782291b61143e5bd81750a1e12a245bcd9d078d15b62b688b58b9a183a1a5cef7064b3c2478d4321864a0c841a548b3811a1f42458cea71d7520966d788251b6119e63368678915f3e2c55c8f8c915b03c403280ec915702342248270915336bc10d8db088ab3c5422a8f16914f2dcc16f87d1008220a23accb730eb2209437348a59eda3dfa451c3b10789142e09882de8a13142c284474f8e9e0c7a450cd2b1a5204be097813505bd227618f82be9137089c2d048999df6225e7868f1e8103020438748939cc60d1c732488d83820b12445cf831f251df63da865906361dc41d885350789164e2c9877c8a1314245c348879bb637ba3f6c7ed16f921f65be858110f9221632a87150c7119863308b7c90fb2df40e085948cc307042c485948baf175c33048718bda05fc35f4869924224ac3714867840207fc397486592fe25ec5c4486396e21c4c34f842c8fff2de43fc87fe90c32de42b38b730ebe2b1c375458f8866163a42fc873101a21aa429c5830a9921464f98a010a6521262c1858912b5211e2b380470749211613b8bc904f121063f5820c907f1d7455c86d8907b084c304482996e61bec5e181ea904f0d0c222841c90472dcc0a287d10df516c60d485b0904320ec406880b09c1207e28c8c230e5920763268164903718fc16a872c90330a0c0b987ee902f06bc15b48158152029c3834813912a227c2994811845e1c2410087f88b3f167c5bd480f85fe0b3a406c79b0f320afa405c65102c91236247848d056d202618280a90e0d201e0a981a30e21163e5bd817f0bda1b444b1895f06be163c27d4805850a027c13b48038f321662400cb710d421c4c21647ff96f21b8c37588c70eba0bd2146c6eb051a18723fec9f113fa14ca36bc1c103522dcc43981c30dad088e033806b01e5087610e822308c51fee0a582b68ff3) (ReplayFast.packedGroup 6 0x2946620861c8e4f175c59384188e431c8439382f48b4b175c2d28b1482fb127c0be4a4d860a0b3a524c66d057d291e09e81410835290e0b38149083527d64fa8469134e051c20a4a4196e2119c02386b486cf14441b34a3d96f21ce461586ea93cf086410a8b8680fb0b7c30a808f00ef01f44f38077017d0cae5bd832b0b1a0d745fd86fc947300c40358206946f3bec7c98f0d1f063c7c50489b6946b3de45428f7a9467024412d46a196e21a843898638946309845d68262844f118c515421f843e089c2314a2b88362eb420e491b8ba2183a470cb770b562eec16547838f06379c6f9489396f22ca430e42338e5e08cc36f484185ae0b3a155c61d05561bb241ecb77038223820bdc15902f508d62c3823490270c9c5c385cb082d20463af8b7302c61d7441e86f08f47204c40847a196ea111c22187d910810b1e163872a87fb0ff43d143b787fa1e821c0c381076d0dc61b88dbc86770cec6df47a392361e8a1e1c91b1ee50efe1df889307863ac2448c3bf1d590fee1df8eaa85df3cc41fd42eb85d62dcc177889116e103f607e8b7a93f7067c4fd48fd91fa2dea47dc8fb16f1103e2f6809f081e02c421c498d931a2df23e7c5d30f9d253e2b3894e8fc31f845b94a29912a1c5c38445b18b622df2430c55d10c11f6e3ed8b768f831f045be444f86fe113a1b3c00d06cd25561be849d12a91dd64bb867513021dd2059c52b0165289e24983e9067a19fa3e9c7d316e9154e2a98b7c8adb11942b6481f903e2dda27ecb7b027e055c27e4a25905e1d4c3cc831e91a30d1c5b588d08ec31a5c3b04185830a2e1a511c49d093e0ada50ec6230e45286e214872294232df42148a0d8aba152a504cf2f07f527ee4fd8b78940f016c37f45738ae6183a502c2d905a22e1a079c4a10c9603ca501c65709420e924fdc7f90eba1ce24fbc757063d27be06580cd056d18f631e87a093db117c5c349eb8c0e2dea4f4c9db07ca2e1a03bc07700f6097a48ecf1b0aeb24747958574845736bc1158db093cf02ac058825e80fb01f4056825e93c72dc42168c0b0c71104e23489f9068a104a47ac021003e228447f8b7091af2de47b38f6d1f0a1ecc3da831b11ae14d43b888f50cb12786279858516f50f9676383e51d91276e76483e11d8d1eee7638bf31d910f2e3dd83ca8be324342f849d991da2dd24d9cb75038226ca0f5cb7303d62e840f44123824633bc1908d1711fe0314680839a82472dc46818cef0245240e4818b7093af053416f49d59bde38124e9cb711a06048a348c69116e90a6610b81ec851f0a641478b868c2b0a0c30a49d196e2011c17380ea8a0717142dc44fb89f6050c28149cf96f22ca447d49c5839600341bf803b1389273601d83a493970fac2f4861e93932dc444489c0938f0c0414385df014e09e23f1c49d0fc5271615b86250dfd270e325816493832dc44ff86570e5d26fe23489ff120118ae2f6862a8a4f054c0f642a19f163e341508526909b37ec4268dfc937b2dcc16d86fa93770ea45f183a68d5f01a403680ea8b6711a44fc86ae8a23030406182b6816714442948b7b05be2aa405940678b66019c2d385b513751b060a286c105bd26ee4c88467012210624dccf1f1f263cbc7c183fb136f246c7b849b5814e26720d7cb73035e1c1a4d9c58906d126c643b8abf0db926be04889a68eff0cfc16f45b38c0a16cc3bf499797c610624c6c5890f811dfe4cb877f0e2226323bfcb710efd26565bd858109f51dfe5bb899506121dfc0a98b72935b2dec2c085028a3b147454f8b7a93570d0c4cc49a788d227d420c49a186be1d024cfc093082d267621d8be90871266620e8ba9082d17665bb880d0bb125fe0cc819512fe2dda441c88316f1265e0de8b74932b21ec0a98b7293272034308470796e6159c383498f919a000c16f498d84862dd24bfc873101a1caa441c73918361b8a383c04703c518861bc86208167000c17a406780ce110c22385fd0c0216cc2d6870716ea02cc2bd83270fd60e6211ac57b064d04c65b8813105c603aa080c0b30fdd019e0808067061218145bb85a70b6608d42a3897f16e6220c231898d10f61dfa4c6cb7706122dc4233898d006201ac2e7498d90fe1dfa4c5c27b175e09da4c1cb7504162e8c10648839106053c38880bd04b9220e5bb883302de1c4406c8883103d25fe0a98706925f119c423463f82b2132229bcb710086119c07942358a9e06f45ba4231846208d4193440385de096a080c0670c0a2ddc2fe86010b4e16cc2d685370a5e100c5b9863f12fe0404497881e92ff110c223863a925f220c086892e91070c14106410190660e64140810104bd21fe43f887b01d6010c5b8477f96ee2c2c251879b0e551c1e0a58b748cb72de415f831d0e0d18fe1218b74880715640a9832705c20a0413242438166052a033c0670a6e155c121817916e9090e2fe86010b6616b4388824304f62dd417d832680cf16cc31f860516ee019c32d877f16e606bc201465b9616024c0488b710906195c32d872b16ea2dcc0d588828c7f25fc23144ab96e2195c255440396e618fc2014883842e0792201c153037d019e2d989831316151c29e8403080e16cc4c6860516ee220c0228067005e2dcc43d89871615220e3028b77074601bc030898f11061dfc37d498f930e2c2a4c6c97f08c5262e0488b709313)) (q (ReplayFast.packedGroup 6 0x118c33446c38d8614d25d9c5751d4e3c6c75d8f0917633b445ae8ef6975f00f40f24bad96e60b540d281ea9757029415b435993720d6249dcb7305aa24ea5d4c0050d152e9e01e81e297433c2448e4669887e10ec1a88668973f38641c04b9d85be10241ba4b998b7a37746f74b97814e299a5cacd0116e2345c47f8682972728243d289b71f062e467c987478cb220222e4c5c9050e1d1a244c71b09112e3e1d68ba107551d2e3a5836c971b1e944db888b91160d624b0c5290a560b7a3f1cf8b04ee3e32227c3f50fc50b9617286fa8187015c061844e8c7f0afc285c66d02c904ae095850a8b872de42e1863e876b0ed45bc477b8ef21dea06fc97712c1037606f80dd07492e2e6fd82971bf92e1640c866a97070014335409b81360b7a5c0c1590e212dfe76388651d91079e329871503cd2dbe07283a490cf199c433895c96db15f45b544cb89962de217bc8df12ee2572165c2f705a20b2a5b5c7930c7907f60fe842c96d327e436f4b67807a02640fd86f096cb1a34404423984720bd2451c38d0d86228a228c45505be3c542288f1696c70a0413e4b6186221f42553ca5f0fdd235618882f4809b2d1446a842c806f00dc0264aa395462a9c5c44b5f82c607a252bc64d0dbd25864b08c1112c929564bb82f480cb34a447a806505bd228e18d853511451dc60c0859e830b1dc429a416b874a0ea40b581848bbb0bac16a872a86d729542ee836a91af177446b439d94aa17741ce48dd8bba2372477cdc519de23ba1acc5dd06b11dee52a877a865337146778a5706511ace6778dc50d651e4652a87908afb29542be41b999de06e2341ccef1b8a1a0a351ccef1b8a1a8a3a6ccef0e991d2e6778dc50e9524866778dc512410eee6778dc507750c8667783208b7b37142de47819b8a1e02005cdc5001637446f2431b8bba0c6a29ac5dd0a692d7652a8ee696b737146e74b599b8a37325abca551dd12d56170821503d11bde37986f712b5013602686fe806b00f401a48d588d20e92466c1550e210ed60b085c3099105be0b7871086e7371452a8cef06e61dec54283b4901317743b988d48ccb03ec13042778a3a0c44466417782ee0a0c332880904ed2d4e048851e96932d4c5a48b7c932b17b44ca4b5385820b0c5be85490b022dd25a8cdc519de1d342de88db07751dae3b58380969f0564547416787de264420d40ff82ce03fc16f40af815e01b44eb4b4d88ea144a5a5c17f0fdd098e07d82629693127c24e8624968f05845474a858f763aca53ccdf50d71087e5428a791629087610e821f064d2d162168c0d08552d0e58a86dd0a491f560aa87d4909f2df42b387ec899f379c6f9884e8997133c5e384ca9683297c0c087ee967b3c6c21b4b39808a0f544dd4b35808a1882598c9b71f052cbe4878911057d2c3e0e681ad0ff22aa45bc855d161d273623389cc9657118c20b4817836e205a593c63716252c8e3b6836c894300dc4dd404b8942012c5b9497196fa1574233897100761edc03fc0a507da01fa58fc2dd0ad92c761e8832708e2117c2444b19808a1bea58bc34507591ede36389150a950f2e3db83ca9627185416f808f04c52c4621e8bb5087d2c3e2e083450922133a586cdfb052637f2584cdd30b76376c4ea4b0588ce24d2581c5690a992bf62f486be95f305640a543b399de345c47f83b293a7185413e439b99de0e6c4e94a899bba37bc5444a61814e2982418c3fb1d7d20be4178831057d2bce204829d07a10e6e47f839a95e3058c38341b383662bb62b3854c95d707044074ae982c6058430e412982520f7c244406580ca01b41d4406180c200bc1d44935868a236208ecb73007224d2077cb71023a03ba3f8c35d0bda1fc2573cec70cea3b22572c0a708692b8e76a86891d8e3b244c08ea712ee2134570c3811c0a386256fcec70eea3b2256ec3e9056d2b6e07d82de95b302dc13944378aea3db221ac43517ea10da56bc0ad05bd2b4e1a5857495a3118c464843b013a0b7a51bcf6d0d863dfc7c785768d77055426440ab882a02ac20e438194ae0e021b5ca570f0637d41b58e070f1238743c786bb0afa0fec3c98ebf0c7a3b543d28ee9146e0d621b6ca5706d92b3652b86ba8f0f295c3c34acb94ae0daa1b9ca5706e50ed652b83b495932c6c4624ac585be118c19f841a957317b455ac09f08712ace2ae8b7c95630d3c39140bb817602e40f442c596ee0bfc16248b3883a106419f88b2955f2ddc302888c81df2dc402080ee955b2df42458aa58abe153a550c07304e5141e0bf85068bdf17942f78b14952b0b544074a938b12165a548c16105aa022412d474587ee028c3a24a8f8ba6096a28fc5d71652096a28ec51d0a3e0b7a24bc49716f92a365be85670366152a446cb7711f22ee44464a8b9b5e20ac6d849819d8e26047644a898b76381236cc5690aba1b624c7c51f131d1cde5bd873118821cda059cf8b1f1a2aac0594a7b85d61b7a534c00505e9263e28e898e94cf0c0413c80bd04e52996141826094c703a42674a61860209ca522ca450b3126565bd817f1329297e1438281170d29760c0889c93170a0c0bb898a94b7060418f4837906a20dc15f4a5996ea0bfc0e0847c90031fbc141866a8d432dc43508c0b1001295e71382eb1c490cee19d8d9d1b4929561f78edc81673e2c0598f8c913b0c7444e4a538db2) (ReplayFast.packedGroup 6 0x281a4cbc997082d31ee058899718ed22de34b8b751b3a369445b4c79803e006404e8463087531de0588097082d046e1108b74817f112404e811b017d31d61cd86971b4a2f4c60342e585ca2dca639cb7b06b612744844c719f26202632c880898df195c56187d698db2dd440c85890d9a05e402a87ef08c6185419f8a2a98d72df40d4857b0ab315642a64c698af615322d8c5b116f524866f3892095472a8c7c54b9b97362dca633cb7d091616042a843f1801a0fc45b1c0890e1d22e66d78db116ea22e45b14c6582e61afa32fc5f3014e197a631c3ef088a2662630c43b145e256a45ac21700aa173a2b7c56f116923c65bb82d711e129065b8809105ce2902332c15b0cca07b23a3cf7b0e8e2dea351c39b0d2e36945e983c70b7a2bcc6e986a30b761daa62fc80d186d317605286c697072e0c17a4a6382fe1552264ca630991316e525831e98b321ec39542a3860a0a8a621c1731885315e51d8b7a98ab19144f14c538afa1e4a2edcb790eaa28fc30e42878bb60a1c13c498f879e0f544c74c5182e60b7a624c80d1891263e14f898e989f0c3436647299a561ca469444dd81261372479c8f3057d2d362f58b4c80ef185403b82de935b2dec0bf89ac9727071415b805b08f92d8e11082de955b0524556473f860a0bfc39f42fb85f62d8a096c12d02660b7a556c13d0df9294675386891d82295c3c58f0d0f221e745c942e383522ab212fcb8714be0b8c12f473f90f61cfa36cca510db131365108b2f064530e616f840900aa0f32552c1a9154907160e28c38854706041b4429f85460a7c16f4c4b82e609fa624c7550dc922de45b8c4791b62f4a622cf9b0cb1310e11087d281172de43ad8a9d0dd901de04580769883051c30a45e18bc22d32576c1a915d930f6052899c91332e341fd88989877179c0bf8272905f21cc417872a93ab376c4ea8b9e865f159c19748b78ec222dc4ca474f8ed21d3a61cc1bd056d30de41988730e5530d6161872a986721d43954c319c0a27ea617c15b05bd30b63b2839b12f12d661fd8b5891333afc44c45838b062df2453c01b003200744534c299daa1e4235bc6b71d3d309e10981ea984b2dcc2af8c1f96e60b5460f49bd937a2dca610cb7305ce1c1a60fc16103d113065b9855f02c2130260dcb7d08522a321a6c55f02c2174c268431b86360d320a9cb7302a6201a1c0cde70701054e0a981f103d1306655d8a970dc5305e0a9814a982b224475f48999daa2262609c53317122aec3764bdd8886297a3e1cb7308520e4c3e145f98b8a0fac2fc47518eae28f21e2c751063d0ec61d883c497b707940f881f704f6303412381e28dab27bc36a4bc793f615f41fd87931d7e18f476a889917192d9e69587211a512d6e19083c696b33afc5abced514ad2d565ee8ef691ef2ddc0d288f6968b1714048825e93032f2c5ae89810ef221345914037806e0ada579cdd31bb61d8c5ed49c596e60b9c12b870687bf297c1ef8bc6931f2bcc14d83d091673e2c4c78f8c8e8f0f0c46b8f8309e63e4c3d98746834f2dcc0d38b66891f119c4594367802600541b3417b891e05ea3c3c011001e27121dfc787077d2b2e56583be8f131e1c3c443b995961e2218dc31b07710ec618d83b08f232d5c3c84acd96ae3bf252bcb571df50dc61b88b5a86770cec5ad49fb9c3e2b324cacdbb16b11ede3db8b7c83cf079c5b8493394ae2dc2486cb5516e524264ca8b7a836706cc5be481d836a27ea3b6cb4516e11d16486881c818303043a244a989522dea121c909126506c605b824280bf19cc02f40ff816203fa01ac1b100690db63b6836c946f34ac6948a3711412a8e5518f8c8143022405048bb808a22ea54ac1a515292486490836c981f023c05f496192c23e2a5c9c63d1e3e2e4a606c24104f5302e139807b04f53026702876a980f379c5444bc7978e1852602c615177d1ace0b1825a87031acc1c04c038bd22e125fdc1d5057d2fe63c98f0d0c7a3c7c5048b8d9ef22dec5bc8f670c0e2e32445c7a511152fde2de876291bb3db446e476d8d0616ec3b648a39efe3e4c7c786590aee228a128c2510c892fd615e827291332d5c44c8a08864b0c941774bf381de118a5cdc1e917361bc21a4c34916b12d767698b5c97e320fc2174bdd9d4e2f725f6cb751b3a22a41b94bc588922ae23eac4ff114d0c566958d29062a228201ac0cd0069068e0d187d48d032f141b645859f163e342c2852b0a521a0251bc0050e4114d62ba8a370a692fae4ba864481bf237c06f4be796f62a6c46f87348d7b00f41d4451b839e06b40e6851a852737ec6fe884d052e0a4c35e4b919f0623743d98f6d1ed2181c5c842e5842a0b925f2c3c31f052f8602586de97bf0b4c167497b9d8e25ec7644bc5976e1db252acec71d92260452a41fd83fa1b7a4bccd8916e62dd46ce88a917891eee5ae87bb12f12f7675d8bca97b716ec702436b8b7a0daa1ccc2fb07312f5670e8acc93173e2c28e8f8c82ef262c0bb49d780de275a5e9cdb916b12f461e78958979b027c13f4bcb9da22d724dec04713790c5618a8720978f0f6452f4bc5878e16f21b5cddd06d5245e5bb80c5122d2f0e1e78374978305e435f496192c23e321acced50f262d5c31e8efb0f4a3c341ac4bbf84ba2f0412f4bbd8b7a37725ddc7d103c92ee6422865f0c292ede2de87648cd3)))) (q (q (ReplayFast.packedGroup 6 0x16040d48b7710660cfc081872d060a2d2c61d817f00f61f44106410390ea0d9c5b840a393360f84759802b0c0a16d42d380a31a2e04845bd802b068e18145bb883318660d145bc8a3b0206028c68b832112f22dec01583e10146156c1a28b790c0e3de47b38f271336112c781860516ee26447778eb31c1e2dd44548d9d1a2e0c8434b8da517a60dc46f084cf17aa3a7c1fd8ebf1bce37746f78ae314ae3c3478f8a09136e3e0c7c98a89173e3a9c75d800b0f060ee43c5857d0f2618f43d28a3b068e2ca440e883310ea16fc2d68f9b0cb20e3418d86c30aee3e3c7bf8f6d0aea0d2c5e5860b0c1104865b88d03064236745ba8b7b1e060d1c1a2833f16f228ec0908979062a2de451d8121008e159c0d489890fb2123c4c843159f3622a41b883210d2e36945e98de11bba37d435c800b0f06383c5ea83bf16f62de451d81211b12181c5948f6708963de47938739161e0c546038b9f11223afc3c589911dde15f43c98de70c7a0db434187a51d521a2475d8a571e1a3c7c50489b71f063e4c32c838d06361b0c2bb8f8f1efe3db42ba834b17961adc4c0412196f22ddc61b81038f5e02ae3af889281472dd40d4899b07c200ac3028b77106601842da85a70b5a17f4300851908ae0bf448880a301562dc461988750a8a159c4c881d5020626442da85a700ce1124047899682070adc08184070802112410e81210a7a1c144c88b7b0a8210cc3388c651589040e0d48741134210ec09e8a2f1092048408189968c8302ec231410381061f42055c0a30b6a169c2d680ab02060adc21d8067145e02344f2832308d2106222bcb7500c216b422b8b710156030c15b81b10d7d115e3028b77132216b4015899b16ea20cc43a89a5186614640d485b50b4e17f43008567067e115c224821d024215ec1938b7516ee20cc4d185d90a5d115e2a2830516f626844cb84a30496023c22b88ce8a5f1fcc617890c88af1f4422b451980c22dd402b80a3005616d42d385ad13222dd45d18053067e319413c82df012e31ea227c08d12050f865ba8c0106590d9e0d48567008e21e41adc7d9091d0abe10982ae86631d5c251432d8b120de447642af82e60832133cb750662118a07fcb790abe1aec5bc40a3813a028c07f423996f2055419641038156112407f402b80562642055c0a306cd00ae5ba81a90c0a01842da85a70206244c29e823904ce00ac489846909ad00ae05580670fa2048401587df056d099e2d385b502062dc413380910829099e489846909ad08e6222841d08d2135a081cb750c0a2ddc41985b50b4e040c00282391802320211cc2390b6a169c222899884732dc46198875088a08e2081cc010c0a18042fe85ad0b4e16d40308b7513360abc0818b708473105c20e809308d21b7c0fe842d03a62c1c5808af70946092c124859f1096099c11c410396ee20cc43a8545060a30cc081855b0ace28845bb8833035200f41d2846913ca153c13689a50bb22f6a081c55b0ace28840d48b071346269458085d91902153c5bd85890af60d6c2c1830904960adc3988421014a0d7c0b981f1087209e4231832702062c621adcb2f057e135c0ea8469086602ac1b28b8f07c219d40b98290855f16d42d3892f120e28844f2846901221052118c0ab0c8103fe03382b680c30ce40308b7b06fa113a030c37d180218145bb85a70b6a264407f83390c0217f42d6806113322dd410e81a9125e241c5808b070e460d6c558835f106608c460086050b4e16d44c880ff067218042fe85ad00c22dd400089a5125e1c8c483835b06be27642c188cf04960afc0ea8a21109108c6395851910e621dc4368305055e0c140d484430b5a17f430085830af608c4467804103020a42157c20d03021cc439982af154a2de429987fd0a5d1e860b1875f03d114be50989e4846314bc172823480c326943918b77156220cc0008b710bb208c45bb883316e221d4396830516ea06a41ad835f088608740308b7116ea2ddc43a88330f410186231855b0ace276403085831036083a118c417083a024c234808f0461206e0c088ce8f43006c396830513b2160c2bd88cf03020a42319c30505e50cc60b987a0828322fc2a7412196ee20cc43a898681ff0ce44c885b5180203fc0a08ab11226135a07fc60501fe02445b8808f012616d42d68c010c66048440d846913fe159c1988b7503522c2c1cb83050c15206e5b88001134a2c2c2ec82308c6716d4600837d0e45050600b801508d228ac0a08a1a872f2ddc40f881b0c6508c65ba87d10352159c3f981e505be012c53d863481ff26442da85a70c0a30045df82310b4e2efc4c885b50c0a17f43008c0101fd08c619c841518ee105c2348017000200542b3842908ce1c8c5b88141134a2c2c2ec8b7503521f443f981e505be012c53d895e845b241c2ad8a2116e227945838af7134e0b9c224895f04b60b7c5748041046222fc56186fb03522dd20b4cb750352162445a40ff802e000400a856708520ce44cb8c7b0e4610540a0816908ce2dc407f8397045a2c2c2ec8b7503522eea07fc339002e005421487230282159c000822d161617645ba81a90fe61f4416f80ff0536204c2bd85a093a32dc4173895f177e27443578ad685c30b841304c818b0223b22b0c2e70c2a01dc0ad856098ff2dd42c4805d189d15be235856e98fb0adc2408a078376) (q (ReplayFast.packedGroup 6 0x19c63388b748a5f14bc5b94a0797262dd23e1cbef0f8501360268b7087770eec63a40118022281a0fbc3bb03ed1f3e43d87ce8987130c5bc465f967e197a18ac839062922d645a8b74855f0abc5ba42e38b020b8a519caa516f9287661b8b769437313c5ba4a1998862dd2509cc5916ed27d66198b7693b32bb45be432f86f20cba4e8c56716f926f660c8b78935f159c5be456f962a30fa05fc08d017d0bc6178856e865b0cb45be49a7892a2be24d0c08f132d262600e80191171261e011801f11711f1602387c492ff0c14139497d867e11145154935809203b227fcb7b0bda13fa486c5eb0bbe279a481cb7902c215c432141e183c22dca3ffcb7914762ca43ff46b395822c84359428d8e26278a128cb79148a1d54375828d04a123265908ac887330e6419348bf841a199456d488f92260f82359c88f0db910161a384050d66187244dc3450ba9224e2498a10910b244c55987ec90f3244c427433386662ac243bcf8f1f8a2d92417c5651235206e044825a8f9f0bac47c477f84962fea0d0c28303410d3624582df0c4e0d0c1a6411b9a062dc468b85bd11de36bc6d88825023628da29bc53716291cb64198b2916291c161a287ce8d7f0ce420a46bb80aa114a347cb75060e1a3a12ec08f04b908a616f87d104520d8a22ec5cb08ba25f235cc567137519c62e7820d00aa3142332c20d00660da232aca210645081e5e782068c9721d4397842d0caa1a7c3fc4611811e180622484188b7f06041b445b596e6159c4de43878ba60e1a2d6cb790ebe2ca4146459d96ee20cc4bf882e8a9f2df40de84a70a91151e5be855d09221fb229fc3ef132228aa29bca1d056d146628c864b0945146659789a30c7d141623380431589130e3af8b290dd512fe2ae8b168943023c5df447f9e1e1e7431e87a50f6a0c6c0c286591f263e0c4db8a0908f7112c78f445787d20ce420d44038bae171458a440185aa18da1f1cac70a090f865be85690a950f7e53382de87b70b5c2e28a32876b2dc44ff8884872f0d7c4758438862b1e6462d423588fa083401980fc83f728ec5bc41f798ea2e7a0c4ca2f143210ea0a6c173041a03ec3f740d7814e2112067cb7106720cfc28882df084a14da05cc80d14b9028e1418c4a80cf10a425082b680c302e406c87d2806322b4231402b8c0a2ddc0158b731616268c4d2880d00620bac3954031932201843028b7700562dcc58589a3134a203462c8b710122169c233879f068e24d42da899715ee2c1c2fe86010e562dd410e844508922dc4233809116ee21cc201895f02c60b7c30e804310fe04c43578569103e00c419389bb060a15ec2a3845280c318145bb802b16e62c2c4d189a5101a31645b8899101222bdc58385a7120e01845bc8ac30e56288461b840313ca058c234861d068e1e7a030c60516ee00ac5b989a3134a203461b860516ee00ac5b98b0b134626944068c5916e2264404889070b4e01843958a2113ca100c23484c30f3d01863028b7700562dcc58589a3134a203462c8b71132202442d38061120e2dd42da85fd0c021cac510861113ca100c4af8b4508d226bc03e82810f3e1abc1938235097e226a030c9910686318a015cc0100562de42af8345076900ae030806700c2264429e814d019e00ac2da85a7177e265c63d844516ea07ec186868e80cf02240478067085101864c885a7005601845df81f7029a181406b85b50bfa18046008997082a31dc22f81890ace268c4d28b0b0bb211145ba854f0a5e1672030c0cf0146159c03085ad0bfa1804044808f00ce0adc01e89bb02420c520fbc0cf0146159c03085ad0bfa18040fb808917c6023c03382b7007a0e9c090831483ef00ac2d385fd0c022efc09085a700562efc2da81f7008a18540a38991132d0c565ba80a710890486141812083f72dd416f87d1017a260a0fbc0a30ace26ea0a6cc010a8e14fc4ec4121850a0f7c1ed83e305bd035e52080cf8146159c01585a7024214f4067801d008a035c067801900ce028c022801b024214f429f86050ace00ac03085a70bfa18040a68469074e1b041f181e50da60f7c5df8089056e0bf4251414d808a159c4dd806f0cfa079436984a281af2dc44dd846701222742067c315019e00f403085b50b4e19f44c884a306120e5c2318400819f18142d3802b0146159c090853f0a7a0c541f081f70a7a14fc302856700c216d42d385ad0c0200840a2806708ce26ec1e7813f07b2053426b890f1322266c4d28b0b132e10fc2ec808908f607945ba82b708fe07ec06b80cf0dfd07de26b890f134a2c2c2ec81e516ea07dc6014401856e02244cb43e196e2011c1f0846702890f865b8804705ce199403b43158242159c29f86050b6a169c4c88b7516160c521cbc02b00c2169c00f802300ce0adc0448c04824318142da85a7072e3004090439796162ddc2b38a21064627944d289a308d22dd40d48315042e1fcc02285d9101a2dc42ee809101d600c42e743678ace006400d8b34862b08b40118397060a300a116c46908c6265c20e808f0efd05d61e78a2113ca11a44ac4121922623b45ba40a3920e264405183470ab62dc4048877d08d228844f2410396ea06a42c088c90d1e01ea051c02b0b6a169c2fe86011442156c4f28b71012227d4116407b96ea1f4416f8175130500ae051802b0c0a16d42d3899116ea) (ReplayFast.packedGroup 6 0x3b1a101c39d0512374c5948523139d07fe680839b1336029c0658f270d2e0cec0058f9b1d663c0c0208f6716f20b0c16082bb1bce21c45bd8541132228ec74f8eef0a92112c2c181ff058617e20ffcfc503fe17cc39a8a9d0e5a374c2dd846d1bbe1e143048df31c0e1e243c7857d0f2618f45c68a091e3e3c3452b8ed51d7e0fec4fd8b09116d07fe2c1887116f6379c34b833b00163e6c7598f6716f23194530818102f207c427b8c1b1b3a22dc6d78a9d1b0e37842678609078e1e0c3c485bd0f1e2a245e341ad8cce06b44ae885b10aa07fc1018648835b06b4333820112b9215e02282170df507a607180fb03d1201e43a8c2e8ae717442b9476982f2201a1e2c76907891f86339818113651d1668b87468e5f008c00f8b7302b61f445d646f58ce6160c1b446e38dc6307437646ab8ebe1f5a341c5891285193634185bb0ed516fe4fb85be88db0a0c23640418082266a03acde71511010603a885710ba3c0c02082b10d560c0c063807101962dc46808d1707361a5c19d800b116e37843c188331072379c26785bb161227ec1df872f13fe17c425189e50e8a193437a472f8e5e3da46e98b7111fe34041818e9f07f62df47cd849109163f147bc8a8f1e4e05842598d871f1623bc3b2876b189a2e7a397c4b90976096a37ac6f50e5d1aae03a883900822df436382fd0945057e0af8a648adf17cc2d242fb917e1fba09cc139005a0ada132cac7137d02f65b9857101790986049899680eb0aec16082c300822df424984950c4a27bc68b81231a021a5c5b888ff116e0cec6f0800b0f06174c2488f2709163de47e28f9b1e060ac42ad8e9f04ca2dd46ce87471bba29e44c88789068a15b41308b7d13220d1424a8bfd092e15bc1a28b7d060601d40398071082a16cc4cb845f09ae111c4898b2f0b2e289432f818105f515be363842905fa009c2cb83a50af6161c22f84a316822892130caf313f60fec130807500e22a4412d856f1b0e12ec25989890d463da47c58b9e84c315b41a28b7d16ea12545fe84970d8e10a417e80270b2e0e942bd858708be26944d184a3101a297c13086ab0fdd02f605e8b728d57058c52d426580822ff416082b116e62e8c60f816100ea01c40df826501f626440aac463132d05465ba84630cca014c2c3821d0fa50106506804106f22df2020ca0d1226288432a89e507de11a40208b7d085201c444d40bd8fc21f642318045105101065108a0d1226279423489a3008200b416182c105620c2425186ab0cda2df42198155061219541a283ef134a203428c863f16e2012c0a888ab017905565ba801700262dcc466815503d607c42a446ab96f61aac5ba44c1901a146205ec675120101061f780410ab62dc2020cab108d2031c4c88a0d005a0b0415880910ba6236419e82b706122e040ac84a304ca2df412180bd16e613040208826985f1a7c3b64c218b061542268c15f09a11f3623380470f9919c610e867096871a9c5a144138126104a60cc3ad08d2304a026cac700992dbe2338b6e98270ea402586b10e5d303e5ba82170d7530162e98161011e31dc1324a0d85820b0c5064ab1920e135a19bc33715610a660228298941b28345be416f912a21aa0a8c15102dd1d0e18282ff0e851d1e6ce8b7516e2340447f8b50853b28242ba83fd0e8d0a6e14f829d053e0a6c32f429d8cbe0a7416f47f783821fdc5bb4b398ace0de459c4601811a1802100c22f0e12080417a4535869614d21adc35b0df52fee3af86e48b3b268c4d28b77101a16725f7cec71d920e241f3846302cd2b260158ac892e7175c59489730f3d2f6e1a3834516f21fe451d873897b306040bc82b70606203415f843108dd2e2e4d289a3101925de75d8bcb12ee3b22549c379152521365c5884c9777317c5bb4ba796e6159c10981e4974b3e0c3d48c7092c736741b888b71bc2133a152c95b054a258a11acb7516f605fc2c08c73013e071411a4a4196e600f452086c10df52e8e5b985670d8e05845d34b9f9dde112c5284b0d88d620ba3e2cb750fb22d7a36cc7fd0ea106de3e28b72813306dc1bf809887c70f8c36c484d909a000c58682de972706542f8880a96cb032401d801096bf2dd41068ba5041d235641288d511712cae222843891332dcc0d48c208e1f27ec44c456f92be2caa04ac31d165215ba041c083012a1c3a5a2cac301551b1623c86c4966b0b54167465f8af6161c5c34031806210622d0c13f0b410f7e2f9865f18f20f7a466c2b70d8e233258cc0a713a52c5e18f846f16bd2c3e4898907160f159c02381448b4f175c2d38b149603191c331816495f3379c544498180f22112055c0ab16f125de5e5898112ee3b1a576c57508963c6a405c79b10152b8e21889a495b7027c60749178cd602ec40048f196ee23c45eb891695af10a42a3495792ae254c39a4a1f943e259a372cb73101a1b9256ac2d5059d2b265be858109361542516c83310ea1fd2004cad500110846186805d0421113e5b88425089e0b7a004ca2d0011238e5ba858111c523ae1af88eb16212b1e025842a95670dfc3ee4aa596e605741098b9a94f7013c15b48e985ae23a212ec5d304b9297600f801907de118c4ce4a4196e600f44b7461f8056187a2d5c2eb10ea16aa1b8c3711b5e0cec4928d891b0e2f646d84a0b96e2119c5054a3798262de2202c4070809))) (q (q (ReplayFast.packedGroup 6 0x2de4281895d0c8a2324137422981c22df415d82c1020e064c5b8804116f226944d1880d0a32166c24b8839078a21ec435818103161fbc1f38bff0a5a160c1848aa1027208a4128854116ea19cc10786cb03b61b04232891a84a3140c128864515de2f9a114c0e116fa0aec160810703262dc40208b79134a268c40685190b36125c41c83c510f621ac0c0818b0fde0f9c29685830a820f741848aa102721d545ba84db0dce012c4dd84e70ce6083c50c822909d20512273c4e70a0513a6232891a89cf0bdc32243e783020a8c45f8673000a191428143dd96e2064c5ba810716fa038424b804105860b0415d858906f215344ec856916e626944d1880d0a322dcc43d8b750b122de441c859b0eaa21ac0c087e106c6227c1068503105a23241284361823e1892189c09f14b9064e0708041020e266c78182c305820aec1588361020e345c19088b70d2e0cec6f0804116f2038424b85af0be61cb46e984cf132213a47bc8fc51e4e002c3c18d9d16ea3e6c5be860713363c0c7b382c305820aec2a08e9f0f12064c759858906f215340d985570ac6361c1e38de70b76177c2f58b0913f60fec5cf876b0eca1d1c2de846701b636bc6d8821d044a0c4c48241939a2e0c8445b8697067637845bc84970b5e17cc39684cf00161e0c2a08e9f0f1226442258eef1f8a3c9c0c98b7486c32dc406480c716e2345c19088b70d2e0cec6f08b79092e16bc2f9872d1ba6133c4c884e91ef23f14793800b0f0636745ba8f9b16fa181c7b38de70b762ed458489fb077e0aac1ee85af16f217cc4c884970e5a02442258eef1f8a3c9c7cd8b7d08ce0f9c2f989a304860fbc25184e1061216941b043e79d3e064c1ba8eb287bb25e43b2876b11222e7c74f83ef0f86119c2b385b512fa15343f981f113a50dd62c4837913b10d8635f82b6855700247938d1706422de43038f6716e6361c1e3811b0eca1dac4488b9f1d3e2ac412189fd126227c449c8ac30946166c11d84db055621bc51b431388e22e1a0c9c4e90be63d9c5bc8de710322ed458489fb07f63afc3c5857d0f2618f45c68a091e3e3c3452b8ed51d8e3b2430483dd07ce2a7439989d2820f2df4070804116f20b0c16082bb0562031406680cb16e2288c39a85f3020e04dc4f78309016e2dd452485830a5a139c0c985890e6e2a7454b8a9b0fde1c942a084a30eee2444189810913ca21244b2812113e6198c4c2412988120f32083c04116f22df406680e101961cd42f980c516e2288c16182c105760ac45ba81070b0614b429d85870af61cdc0c085410212246c0c588190fde048452f895902a204a416f410780822de45be80cd01c2032c31184970e6a17cc3968dd3018a34041cd86970676377c45b84cf1b3a2dd4005878313362dc44c8844b1dde288c7938f9b1e063d9c16182c10576150474f8789149204e44f781b30a9a04ec08f8b731b0e0f1c0828733153a2a6c54f810b040a182408389891516118c46a8a2b072a0dd2083c5bd15f227ec1fd878d0afa1e4c083810f0c7a0d8421e851b089230e4759412988e604a248dc57b0b0e117c553410988ca246a082c3690cca041408483611631292605b810b06d11cd6070899b0e6a27bc09b8107021e10d239ac0b714c1139e24b858309ce1cd2399c497030213bc3994a458bd2140a506c1df0ff121b6231833f178521564be8b84900f20645c28463067e14fa387c475170d140e384870d015225fa213c37916f90e762f2850281c32dd416182c101c22df42c4854882df21b40b7439986ae1f92101c5f30bd22c520d6c17304262d7a0c5c2850fdd038616182c101c2241c5588549124e0e72070c18b1222128c5be82c30582062c489854b0ac601040708b71018a266c5a485491322024415d8f031f36340c7938e9f035a080c0c084670af6161c184862507d21f9422b84270731146e7e28af90e1d0e762c1896483170b04161804116fa03845b880c513362d242a48991018e024415d8f031f36340c7938e9f035a080c0c084670b0e21244d2867303060fbc10783090c4a10a435f84570a96062c10e42039f8a112c777858316f62de451d839b0d2e0cec0058d171d663d9c27b851b153a2d9c6ce88b716a237842678af90f061e244fd83fb1d7e1e2c2be87930c7a2e345048f1f1e1a295c76a88190c1106b616185f88307128c597866d109103865be82c10586080c2ca85870a96060c0d683e101c2039c0208b7913222a341ce8911121e13842518b730ac62d245bd804116f228ec15d8309100618940c0845717ba1fba1cecb7310f621244d289e50cda268c36d8c490945080e0d680c716fa0b0c1608913134a152421489a310920c2452441ff8ffe1c4c40341ad85860b042a482c1058601044cd81ff05763c0c7b38b7916fa16045bd86070bf23f144c8844b1a020e6c34b833b11fe345c45b8de1099e002c3c185411d3e3bbc51d8f790b0e160c6f38f271f363acc4d289a3035a112c680839b0d2e0cec00588b71bc21e0c3c48b7916fa16045bd86071ef23c9c7cd8eb31ece244c016837d10922794339866d08d236743a384a315120c244fd82b707f601c475f8a510f1615f43c9863d171a282478f8f0d14ae3b545f789870d96361c32641ad87c2152c546856316e6361c43d880d11de14646ee8839148a1d3c3aa8def030206b43f782030242) (ReplayFast.packedGroup 6 0x3bbc6ce83710016048c45b8de10f0601045bc8f9b1e4e28ec5be88df0c0e2dd41af8f031ece0b0c16082bb0562130c6e985bb099e1e2407c81e906121d544018de701761bac0c08b091ef22bdc4fd8fc507f629443b587650e8a27bc53081050bd6042c087852d041e2c44084821c83d32dc409c800101ba2394406851881f32de441c8aff15ea02ec2cf88830dd623443ad88d307fe1c92003c13901ba26440208b7914762df45ba82c305820ac41f0800709862de41a388830dda175c0b187551036147c251840b080e0bf434287fa800f010406e8b79147604e416182c107c2130c4d283ef132200045be8b7506be1c8c00380c9018e18943fd830902c62cbc37589e508d2034a003c3ef00020d7c39182c3133626442fc8b7500822de406e8b7d058216542bd85870cc23acc2a5887d134a112c7778d9d06e2002c09188b71bc21e0c7cd8f2711be181c78182bb05622dc468085411d3e213c2b18d87078e001c234839513ca3b1c5978075061227bc3a2400786e23784267800b0f061e247e28f7908963bbc7b3897d1456110c2248327043a297c45c80070b7a03e4579807513f62b7c1fd81b514a21a2c35141b386be1bac30e8a6f068e14da0d7c6230bf1054e1f585c5132d04e65ba81391336000416082bb05622df40a983ef06be043c588415396e61f640a9419396e6085c022864e830707fc5b841659ba616ec3a5415396e6159c3278027008a118a09cc2b105760b04161804116f23d9c4cd8f0300022dd46ce80dd02722dc46808b73115236244928da517a6345c19089791bba301c1b88de114f2002c3c185411d3e1e244fd83fb02a605947e2899108962df477788ff1e4e181c6f380bb0c9a3de47cd8a5082cb26442258eef0a823a7c47f8b7d1e4e345c5b988a91b12181c24d8f791bce193475386891d82295c3c58f0d0afa1e7478f863d14121e944db8f831f2605944a4893d1f363acc76486591d760e345e58535076105965b98b7d0ace009c2d4899107d627943f9822c82a70b0c2fc8b7516e61da479380411ece266c781813916e226442258eef1b3a0dc45ba8b73115236244928da517a6378468b832112f2377453c800b0f06150474f8789180e27ec1fd82c316fa0cbc7598ebf0f1615f43c9863d10f22794234899b08962dcc2b38d9d06e22dd44548d89124a36945e98de11a2e0c844bc8ddd14f2010478182c305820aec1588f9b0a92306c427858100e2146c0138bee82732dd416182c10562031c09c8b7301ba2df4158804116f228ec4c8816513ca0fbc0a980b5035d054e2348b730562010416086250276047c069815282cb244c4838911125e03441b041538e0e058c3e5413b818e18942148339108d04e65b98549183627440a9410788521f92070c463156a2b1206ec2bb058200041af8b7d16f62dd448480bb96ea298c039802880030b0415d80e100022dec5ba8a6300e62df4014ca23005211f203acf671bba29e43c4851b0f1e2db2031c8811231017e1ba8b7c804f07a405d87ee80032dd407082c10576064c013806300ea000423380b70cca0c240688195189a0fbc4be880080032dd40c9802700c601d407080c705860aec15886250272000409d811f00be065c0ca8911189a2794234809113b22dcc405880d0a32059402480eb075601b442a405f85860b045ba8193004e018c03a80e1018e04e4312804116f20aec02f899108ce024422b8445089222fc3f740d38bae024420a407596fa038415d82b10b0614b429d8589109212b448880d10c4a047c06e86b108ce2dbc357880680c72df401380e105820aec339866d00c619b401380e1018e2dd40208b7905860b0405b813900bd018e4d986f506d2083c296853b00ea2ac4483806280eb034431280751321034618484a280eb119c08f80dd075a115c22489d701f61fba031c92712c9017e0c08b7d00be166c251405f96e616d40f881b2804f0f745b88991020e00240c98b7516fa038424b804116f20b0415d83ef134a268c0138b7300be3c9c0208f6713363c0c5b8899108963bbc0838d1706421a5c19d88b71bc21d1c6ee8a7900161e0c2a08e9f0f12009c5b98c0713f60fec1ee8eb31d7e1e2c2be87930c7a2df42b3800903263e6c0708b7905860b0415d830900c62dc42a08e9f020e345c1908697067622dc6f087471bba29e468080271b1236745ba8b731152301c4fd83fb16fa159c00587830f12264447f81931e4e3e6c0208b790c0e03844cd8f031ece0b0415d82b10b0614ec5ff8f791bce19345cf8fc5119e06040c58aa10c4613a452040638a9a244c09c89e500e211a450089f300c619cc51482a510a214943998aa080c70fbc2258eef1e4e2dd41b4820508a613bc5f787d900ea146a02fc4a3165e060c17e866d0cfa28a41528a0113e621442928b890e662c6c1b48665041a140c02f87d90d92018c31f80d310ba034458a807100eb16a44cb4027934626941ee8eb3020e345c1908697067622dc6f087471bba29e4005878316e2150474f8789133626442258eef0012064c7938b751f362df407084971e0601047b38b7905860b0415d82b110f6203403a851913f60c2441c859b0eaa0f141fd886b03023afc0c587ef15421e2c09c857d0f2618f41f385830a5a2ffc2c38229157a0944339820f01f6182428d8623004e26ec084812084a3)) (q (ReplayFast.packedGroup 6 0x28c74f85bd00e622da2dece111b3a0dc42d78acb0b7a2f52307c991160917ee51080008bcb36741b883490b5e383c56585bd17a90cbe3c1832e8b872f54565432f865e2b2a2decde1099d028e05183711b390ee66f385bb0f09028e00585e51ba6170c2de83b90f12384401680a31bc117966ef8783099e1e222f1cd17064222da2f0c3210d2d028e45b832110662dd468b8301018a0b5c05140bf867e1e7a051c99107de10fc233809116f2029c4be80dd014618bc14280be8bab070416b8605101e288400045c39c1e16f41dc402d9bce16ec016432b82fe0caa2decde7001616ec3c245b1867616be0058de10f050e661f4839887430e8474f4203840617b462b45a589fa2ab41d1459585d60b6c395459193ce2e6a2accbfd0ab21b1a1f8c01307e115fe04182de8af30c444b044998932170a2acc3451399154628d85748a9711144d545138b0e144a29bc817119914d626685fb12c914b65bc89f70eae29c4375451f860a0bfc40f416d96fa16044ec414f829e05b425387108a373c0c1a545198bca1972278cb79165228ec3ff82f518562072277c1c30a9913a63dd8bca89cf0a142248ada89b700ac4e544c381222a3a260c5c50056126c2dc44ad97962d74542877884df0c3c137443f88ce1c12213c2b7007a31f2210c0890ba9103e53f8a8312c910365b8809108ce0b5c34d440b893618141ca43ff80ba13d203dc1a90046007c00d858100f50f9e173863087bb2dec511857e878f024431643ad918e18e21cecb730332065456186510dc9028606580a0872b0fac1ce438996ea01744d94207840e0da21bac9b7174902c62bc8558807302c404b841a80230adc1c1803900210d8615b835708790d660d48497081a157c5bc8a3b0b610cbe2678bd4835b2dd40d281ac865b1c6450b870c85f30a2413d42c196fa017c600832c85770be45ef42b18032008403e402f805e00cc37d42ab88c6268416f42a59442000212fc5e904bd09be2c885e084bf0fac3344251835a2dd2114c85716e505360a68b7483ff17cc53041e996f614cc2f141b396062df209cc3f30fbd048e3c5878d150a3afa08dc39b078d044e1fd878f1d7e15f41ac410b9b4a2f4a084c33f0fa1041609e8b2a81fb1b8c5bc40f9864e2662073c6af0086240206ecb290bda2dec51d820281a7199407e820c81a3008c00e886c816b10fc21c8a2f102902be5b48b7081172dc432286e080eb294c5bc40738736156c68140718d5a13ac207402d9be6381a003c47108862c42000c0dd16ea000415d82b1027223945be8991000e244c4f283ef08d201d40578075000e244c4f284690272000406e88e5134a2034016899100822de451d8b7d10f60df4260804116f20c2441c8803056e21ac0c0807300e2022c4bf40af96e2031c048841b015e0c2421440af96e2244c4f28469134a2034251863f048601240758901103202ba045c56f0f3d01d609c800101ba001c016899b1322112c7778d9d06e2002c09188b71bc21e0c0208b791f363c9c51d8f0305860aec089808b0a823a7c21383891d663b1c05a83091072200c31289ef056e06045438745084201d205ac08b0272000406e88e5134a1302045c00702260d1c48989e508d20fbc09c800101ba23944d2880d005a26440208b791f36048c45b8a3b16fa237c5ba899b1e060b0c16082bb05622dc406280c71692024431283090c7e128c0698647036a1d6c0458bdb0ad2175c5948727016a1544307862d0886161c2bd825e800f264406e813900822de47cd8123116e28ec0008b7d11ca237c4cd8f0305860aec158800714ee29d45378a9d0b36034409c804116f2000406e800714ea166c47284c1134903465b880c9018a031c06889a501a72d9c5ba8d9d1a06345c5a88b710122112c7778371001637843c18f27101a128c597863f07de090c33689e500923a7c23480eb06721c8415b8c6d103205e47598609148a01d2068c091134a20342518b2f07de2c0433689e505ea11a411780d30efa216458a40bb95162352003c99b1322112c7778d9d06e2002c09188b71bc21e0c06e813900822de47cd8f27147600045be88e516ea3c0c16182c105762694406800701a20d1c08f888316362c8457b8af5016a2dc443d854110d63a7c05d83090a3102ee4f787450012146444a80bb0eaa2dfc37680750d063aca068c00707de266c4c8844b01ba04e40208b791f36048c45b8a3b00022df447288df1b3a2dd478182c3058203e406480c5018e2d2431180e7020a0424558824308d2138425180d101a61d540d94109824622dc6ce83711bc2010406e8b79147604e416082c313363c0c0008b7511be23945be8f9b1322112c1f780f9018a2d2400380c9018e188c07381050986374c26785bb1f8a3de400587831d3e24bc3c48d87078e046c6f38af913f60aaa05ac04116f20ac431280b516a504167778371001637843c18f2716f21a0c5618ac11d663a7c49784671b0e034c1e388830236234403a84f11d9225ec507893d14162792073c8e5134a20341f78b7914762df407280e70a82146406983a5061220e43aa8569036503e6003813901ba26940208b7916fa2dd416182c105760ac45b8854101f215a42a685870af607a451d8839100606043f7810914be048422f83ac81f32dc42a08e9f0272000406e88e5134a0fbc4cd89910896) (ReplayFast.packedGroup 6 0x2dec10781810b0e15ec0d8825509ea19b425141b183021afc20a834516f213d425181b105fa201c30d82b68bfb1cb44d2831c8bbb2b1418886670ff114be26e8462880f226c5bc4255934a19cc2d18b7b16f209c42e6832705a60954336843084ab19cc10781810c9619b4251414796fa051c2e282318fb221d420c848f01261bcc21541478c62051c0d48567046219cc18285c504aa107419f8345068e114c2bd85870b4617745bd856703520c145948075049e300c3d78228828f17143e1863103520c1433984530af6161c2d18b7b0462105420c8347028e11242b385fd0a5d095620388750352159c3398305029e114c12a853d06ca1b2c2314255880e09542fc463193ea181440045238452190227aca3f13ed08e651f88028463159c43a8b79068a17043e184910472024c0a782310852021c379842a83db06a427a414f93fe024c37986e8808b2df4022885b060a19cc2918b7b0cd6053c0f645dd92fa18443e881ab0f421e9c127841884ab159c3be813904aa093c2ee862283db28ec2ce872d12fa13743dd414f8ce60c14022852316f619ac2b381ab10ea25f42e286110fa2114c2c3857b0c620d1c1a283390bfa14bc20c80930122022412a824f0dbe0a640f6822d007a053c15b463192fa171430887d10ace21d43be8093049e1e84594884a8a5f06ac3d383270a5e1ebc59480748bfb17f431847a78fa206ac3d387a10a5e0ba4193466b8ace06ac5bc834514561f6448181611136108412786c70bbb00f40f6452383560c1423e404593ea06940228b7b16fa0c14339847c808b011440b8b7d092e27d40d2830510ea19cc4a7881f0e5a2ca42f986cb0bba25f43f2866b0ebe000c14c852317b6095412b8414903f2de41a28041092a124c04c8421056d205e02289f516fa300440048078e020002400c1a5060a2b543808000808b01145be47c3868a170420a4045860a0114400804513ea069443a894f0f8520064818a3b0e5a17cc3f2c4dd10a91f7e0e784f08f871fcc4be872f0b8a0aaa022c305008a1f0c4fa404593ea21d44a787df058625f4481875f165228ec291884b0e5a024c3dd889b182e0d04001804508522f6c47d8ac307491f7e4fa81a50bf62cd23e1c6050bf11f0670882a51c1d1eee2f9860b0cd51e765b88d0111fe06e2340cde70b761a023cac3d716ad1e462dd89d48f1b3c344dc88088f1737bc3bcc5bb15c10dd678687951e3e18f4504837483ef22840fb47259ba61c923bbc41d1332105c5b8809308d221d436f476b934a2eea3b4cb730abe2a923b2c0ad13011d8e47a88b88d5f3a9c357461f88120a541e845ab87d6187a26fcb71012616ac26f47619d521a723a5c18111f91d1e0cd8199094512161f68adc85932ddc2428bd705910c2e2f5830a8c871604283409b8136274a0e3c1c716e913765b981a90ace1fca250c35d0bda11dc572448d96f20adc24681590c8512265ad8bb686a725843d487b50636061432c8f931f063de431382df06a62e72213c28509410f3e05d8bb6870b2d5c3648a851d75072e2ae84bf137611a45f0405180a216245ba415f88be1222028c05109ba2f5c15287c106821b1a02dc2b70d8e03fa028c4dd084e0e1402d82a500a20acc2e9815f00fa072c4c88bd70dfe012c2ae893b079e0fba0e5cb71070a0094271855d0395109e5ba800d06f5016e3a384dd001e0bf40068a27057a2f5c15289a5094610c45ba858900b60da40c08a25084e2dca209cb7100962b1c20983ac89bb0de451382a5068224545ba85890b2d0f3e0aa822d09b90d0605283ed16c50a5604f85df052a09e20e5c3cf06820ea2028c1cb00a11d1e5bd85ed06562dd23a2cb750382239c0198a5887370e6c4ca8d9d023506ee0dd82d7101d081e1038b748e6f2dcc2b881e48e6b290c52386fc8ce319c45ba473387fa15d4382472597ee16ec570420596ea017418382048e47345c47f874c8e432f4c46d83208e0b0f0c5c888d68ce3112422286708d4f1a9c2928b148deb2edc46d867c8ddb2dd410e898287132dd418383888dcf0fac260461d96e62b0c30e420990f608222f3c69b099d13062f384c08dcb046c5db461d8ca21872371cde70b761b866f78c3086570cac5bd4321864226546ce8b5a865f1e0419745c38d2e1a6c3c184cf0b8516fe51f85be87bf2cfc1ef41b98bc206e2364ced714ad1b1676b8acc8d833b5c3c841239122048a358c8911d810fee1fd81228d5f0fec760437186e2377a351c3711bc1002e1b8800a86770cec6ef469b8676378234bc33b00151a2647787628cfb23bc3b2466391de37721cdc39b0ec119361cd869686430c843b0464b906a2c5a083c64b16e1005600a810687770eec3264235814a08d21f1c3e316f1039e0738b7087032b5c5be41bd87760e020a7c1bd029d146628c8b7a816302c45be43ff87fe2dd2158c01f056119765648b7c8627266c189464f965a25ca323ca9316f90c2e18586c48c732ccc4d8463185d220ba307cb4516f116f61768b0c86f70dec5b24197832e2e4a06bc5f301ad04563398305022a1c2203dc07b16e90eb61d68b7081a30d4406843c5947e0f12171c2e316f916be510800080e7028c2de80730c1e2de474f85af0ab6288455889a5000224e449b89a30c2618765b9887317f516be6ce8371116e16bc70789630b8501ce0398e9e8b7b))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c01f83090ea61d3c237844b03be060415187e10fa63acc48389411d3e3b243c4878f0afa1e4c10789071d3e112c7938eef124a179c6f38f9b16fa244c43a855d068a136c60c8fc500de161414981f11bde30c41188f0d1e3e28241fe87a510123e4c7c189b71ed20374032853917ea302c3f780a501f60adc19982de80cb2df426d8fc5110a3174032420f96f22ca406e86b3041e00ac3f78241058d083e396852d14e22af44418525062e08dc17c884a83f321d42fa8b2e83e3198c5828d00807f00fc37f40658526241c74f89250642179c6f38f2708963bbc7cd8b7d122615741a28885092625c4680858500ca37bc61882311e1a3c7c50483fd111626dc7b480dd04e501961908bbd0cc6261c5d4806483bf07e45b9880d0cf506c60d88b7d00b201145b983050ce6227c44a870108fa2dec0f881b116fa016433987011322011433689e503be0fba0f8cb790ebe2ca40a389e503db2de451d8a0113e621442928abd0dd5077e5b9830508fa2dec2ce885b113e21d44d284a308620c24237875308820604107855d068a2dcc2348a0113e617dc39e8a03084210a20d8cb7d005601145b981b110b616720d8cb7d00b2272c380830516f217a44fa8001059e19b425186cf030230320d5cb7d09361aa206ac0a70bd22112022c991008a0fba02dcb79068a2acc02d404581aa241c02241918f4a2d5c3c6418f8ebe31ba022c04508d21c044f240d581aa2df209fcae116a9035602284671a02119422f8e9f01aa2f3c10c821708d222a418288750ce611f45bd8f79121a06ac0ef891303ba04fc0f885870b1214e47598f9b121e26942518309036209243bf89f5186a2fd404c80a504aa0a4209fc04508d203540ef81dd035600ac7e28305179e19cc23e8f7916f6367400588a908ce34043268da517a61a8c3c18e9f1e4e112c7778279008a11a406a845f08ca06ac2338875060a19cc36687d9121a077c4898213042e23b44cd8493031e279c0c88b110876027c05287d1056e04fc0f6427996f23d9c303899b1e06128c26785bf0f12216c7078f9b17aa0fec2be87930c7a1e944048f931f0626dc5048f1f04623c3212ac333056d08c612a821592a23b247598b5883db00f435c41df8e0227920d5c0d5008a117c2328305179e19cc23e84671d3e0854109821708d221d426b81ab0b12197c759890f129626940c78b7903be1dfc4fa8001152906ae48989d8831f171c0aa80930de610b206ac0d5008a11a455840d596fa06ac3398305046203542d18b7b041e06047bc8453031e22a402284671a02119422f8e9f08d207b42bd8eb31f36092212ac941128a2792124cd9d001619346d28bd30d461e0c793844b1dde00ac4cd89a51f8a3c0c6f384cf051e1e2426b8941165e3b242cd86cf0f1e362442d857d0236383c3c98bbd17aa37bc4188ae116ae3a9c7868ebb1e3e2f2c504851b0e6508c65be81ab1d3e0c1433981a903da1f4c22985a31d6606040ef81ab008a119c2348673060a26940d485a316f6114c2c187d30302159c36589cb028e0ab426b8b2916f621d44a38885165e13dc25d84b90b36293c3e386f10dba118c27c841283bf160c2c3857b1ece2dec3038f79008a119c680846508be11a4454899b1e0606947e289a51b3a19346d28bd30d463c9c2258eef00160a3c26b8941165e3e6c764859b0d9e362442d811b1c1e0daa0d2c1a5128e233a0d5cb7d060a19cc0d580d508a614e448141b18a72240a0d5cb7d16f2174c7cd81ab008a19cc18281ed13363c0c4d28eb301aa114c2bd8587041e06042d18f791f8a2de42b88f691b3a002c45484671a0219346d28bd30d461e0c793846517c6117c74f844b1dde1b2c14781b112262504597888506b23b245128d890236379c2678bbd1bde1e24618878f106215f45ab87931e1a18f478f8a09136e222c7c584b30f8e1bc423181d180961dda0d8c04508d2135a0d5c04508d22df45bc83050ce606a43e9849108a6168c0c088790b0606964f28953119d053e214884e828f28ec39640ff8d863e6c2bb40d583560352022c04516f901861a285c10839011603087d9008a077c0e880ff1652051c182867300c22f3c23e414796f6128c3ab8a2b067e2d845ed40ff80c21f645bc8345145501860308b7c81ab06944fa4061808a012c0e883050ce606a42b387d30b4606045bd80611476128c51281e480c306a42b38045009601843d681e480c30c1433981a908a601144fa81a916f230945bc83450ace280c29d8902808b011403082590461018606a885b03aa051c18280610bfa16745be897d09ba1eea030c673060a03540d5820f08a621d4022814f04b22df45bc83450ae20c14339877700c22de41a2857101260d9429d80ff036210a2030c06108c5035602280d504b208c206ac9f510ea01140a781a5060a19cc4d7820f0302035436789a3134a2cbc31f40d5860a19cc107845304b22de41a28b7d060a19cc3bb806116f20d145be809308c60d9429d853d01fe06c460d406180c2035426341b1810e1bcc2154045808a06c410b8213179e1f641188ac504e22de45be8297060a0924182867308f909265bd8a3b0ade027c13c41b18c9e0c1433981b10356075442d85a316f626942ce84a3086209245be86cb080e14bc138841b068e1ce426e85dc83632df4182867313ea069422989af0b46) (q (ReplayFast.packedGroup 6 0x2fa416f8343131a12d45ce43539e4e112c7818eef1a0219346ce8da5070a1a6c08d8bbd14f22f5434b8783077e048c2be879308c63e6c5be8f690c7a26341a2848b1ef20d4c2ad8b7086a73a7c11b8f0d1e3e28244db83531f0600843d988091f263e2c25883ef055508865bc8f670c0e03741f78669062626d44ce8a2f1e4e2b9c16f8d17015218f400288ff06da1c3475487130e2a01bc2788f0d1d3e3c7c11042c185822dca1acc82515160d621e5ca1513e22792110cf671e0628244db88d70f5215d4404834b1f262f2c7c1869d1ef20db43f88d1684272dcc1098220874b2f2c56941eb9e06112c3c940e396e61f64114852303d6118c071827e86eb048c14e857d06e90dbe09b82b685cb1714172435b8f260a5a18fc92b08650bc63f98c0285cb2dcc173820a853b3acc60a8086852f18f475988311dde3dec78180871d4e3c3475d8f1f053a28241a589b717963e0c06f818d0f661f8c6384289829a118a04fc09f08922672026c7130d3e013213bc39718c1088e31982ae822f045c568422182b60b9c0f542159d523aec274420b96e6011c1ad41cf96e61fa441441cd96f605fc2e78277095105be419816e833f0d2c21b419d9bfa0a246fd402380460084573418d833a067c52a414f839a073c52a40df8032006c573405980ca2df44198058812b2dec633848b097a26b2043cb570d6e08da032c0df106601945b988730fea1d7c5b8867313222df4048866d08fa17f45bd8afb07de268c4d2859d094620342fd807f06120c7c2df82970b0e2dc4233878704460adc22b86bf043a118c0c6822106de1922032c05f134626944198b71008e119c0328091101a2eec2ca85fb01d9019606f820b16f62df43398b71165226441f786670cda128c1848757010e161c2bd85830ace011c7cd8d030c9a36746d283850bce266c51d8eef1bce22a47e28d8905ca046c1488bbd1bde053c03287cb15610196233804700e6199c5bd8f271d3e0fec2be83a5046e0854032809500fe10a2043c4670b9e276410b82130fb210a40438ac50796106a0a7c46707de0bc41a280f9064e059c25c8087029d0f2e1888bda841726444198b710ce605fc5be858108fa082c28f83ef0fb2271424743a796f6122c45587d4874b3d9c781844b17f1053e0a78b7c870b311c1cd435994d222e20a2ceef08960f2a084c9fd0c71037e4c880df16e62df45b889a50baa1d1c5dd40df96e20d645be81a908ce19cc3368c11070a0fac06f84a3061210a404485f90b5214ec3cf86010212173a06fcb7d0e8e0fac0d48567008e119c3f68b070b5218043e8876b03c902564e88095074a0e9c0a28347103a037c17a83110fa207921acc35916f9101e1268dee873b13142c8435996e20d645b988730ebe0e742ea85f509450d665b8835916f62ca426d866d18220e144198a3b00121f6c55886d909450e16000860c86d721cc56186aa86cb1ff431c853286b32df424d85f884ef085c13b433396e6361c4128488865720cc0d2828f16fa1b5c0d5431782f214da0d2c55b03490816102857e85f312b477b42dd833e1f7a151cda50e41063e43a818e852f19cc0c087d2831f20340c742598ce6086c2e742319bce08c2126c66311b62ef2125cd17064223fc1d981d58bc2179c14888a91b0e198c37141138bce170c5ea8112834b2df40d28833051e21d42a2886b03aa0a8c15e82b31b3a26447778fc51e4e0b745bd828f034a19cc5be88330fee21d42a2886b03aa0a8c22682b31b3a26447778fc51e4e0d144cd8f03089601447598a2107de128c3cc824d04963e6c5b98d890692064c14b88a904b211a423389e5129a251c17c873109ee3da45778a4f0dba13e421683ad0d3e283217cc00b124a1a6c3c18e9f099e1e247bc8b7b122625043e68ec91a021e3c08d857d177a1b8c3c982150c7a3c3478f8a09136e3e0c3d988091f26199c2c242dd96f23d9c4cd80dd07de128c7818799089628847cd8b731b120d240c988a905ba002c492869b0f063a7c267878916f6181c7bc894112a23b24759878f0afa1e4c31e87a510123e4c7c189b714123c7c786821505222d6c08d8d171a02029c2338b0f0c2d0b764f284690fc90ab6419805116f2037418942a3944220cc43a828f10d607542a2800109461e6454a8b7284b309c412c841c852f2dcc2218447017a1f6416e82d30cbe173a0d2c991034a00ac5be41a585462df414b81d5055a0fac2f484a3145a092c0d284690fc90ab63cc84a285470a5c5be81c716f619cc2c1858b0a9e152415189d90426085c21483eb0b5202240aa42a383aa2dcc3cc84a2852f20cc147887510d50a4e5828b9485232ef4371428f906600fa0eecdef0ef1041e0ee810684f32f2c362426d90ea2c9448c41dd84d6077210ac9410429095622f8508849330543ca42379d4e01ba118cbbd0f1508665de8bf6841f116c45c42078d3a12b20fccb73101a23ca0f8c1db0d71077e6ed86e083bb2a5c54c84f90e9218e20d8cb7b0bda0caa07dc17f0b1a081a04ac1a916f901be358838480cb383c3bc40459f8a3bbc77b8f0f08f611fc5048f6907fa1c1404a8550807f06c40ee89a5060a2df402c867308fa2dec2188f791b3a002c0228b730e06178c35187831b0e345c5ad89250bce1c0437988ff112a244c43a81f910b600041f7899104da266c4ee84a31dde) (ReplayFast.packedGroup 6 0x5b6171811316fa2dcc0d481cf0426019451081ab02da051c4898a8314fe256a109c05f16e5073e7938d89124a2dcc45481131066007c7078b7d1e0600ac7e289911dde0fbc22583490d36170c2678d9d17aa073c41987db05c62df40158147167628ec22081130212084c171811316fa00ac0a38a7f134a042441987db132229cc1f78a3b16e606a459485ed003e0a3c51e81630eae17c41e585251576159c4348b9b04361cea109ca21120e0b920e7ce9f08ce011c1fd88711f3615f468b879316b608c475382371e1a3c7c50483fd039e2dcc02384670ace06a42f6809f042618820e7ceb31d7608cc5b981a902fe160411188ab039e18cc17d42339ece26dc46b857506962f2c011823285cb1334207406596fa06a40898065145a0882171cb79003e2c144c84223891617b41aa850d0c8501660d280588227044c50e87990f36128a089c2231d660bbc74f8d89124a0d241718b7b13220fbc2258eef0c0e007c7bc8e0f16fa3c0c79382f11ece0c4c7cd81131322007c5be8b7303520fbc2b382e482273f14089802304650c4e1788f6716fa0bbc793883304463acc74f8d89124a0d2434d82e316522dec51d899107de080c00f846708963bbc3038b73008e159c0d488a900e63de47078f0300563f1458a84cf17aa0fec4188d9d0afa1e4c31e87a51f360dd440482311f262d6c7c18d17136e035c6328a091e3e3c345ab8ec71d9206343048ae7102206d45ed803885e31d9c00f423396e6011c0d489c509ba08ca111c2ef05c62ca441983ef0406007c2338b73008e2df42b381a90b120de404f86211046088a177c2ef05c62dec510890705e220cc3ed82ef120e2884171810916f6002451d8b2916fa00ac22084cd07962ac42198533126224dc336833114d50bc6558855b124e016421942ef96e6017c171810910662df400f89910fb62ca45bd8a3b07de080c0158b1516760a3c4838ab1079624c44de86a685c7007c3b38b788583002c1dc4293920e2884004810914762ca4419814708821334219866d09461d5c51e8a9714da29bc29a428f96e6157c0d487690b12027c45a82df0cd2152c23a84710b8e17341ce426b88d22ac2119cba7055503a60748b9a81fb2de451d87a301f90886339847c81fb247c49180fc842f10a43e641dd96f22b0c3cc879b0cb5074e3268da5070a1d3412681dc820f08c41ba40618bd6144a00fc59d16fa007c5bd858116e221d45b981a900c2159c4198545060a1a442f6817f12fe199435680a5046a0b7c24f8a23155a13f421486bc80c32dc448384e4803f1674680864d16e201846ce8da5070a1a6c419899108963bbc43a8545051e27d47e282211d66383c7818b731b121794454811b177a29e45ea8de70462048c14e857d1e1a1e4c78f810700c220cc4c8844b1e0608847778e0f1a0219345b88d9d1b4a0e1434d8b731152362408d8bbd14f22f54118829d1e1a3c7c2f281230afa1e4c43a8545051e3f14759821701261a7c1358e9f1d4e3aec0e9814707de007c1a58f9b05de0ff479385750e0a3de41718a7f1506244c510895a83a73c0c7b483ef076e007c1a582ef136e3c9c160410796f23d9c0a383b716763e6c1788b79165228ec5b8887513fe241c0838a3d0eba1d5c25181d3046610bc14942f19d3e3a9c1788e0f1b3a046c3268da5070a22a4118844b1e063bbc34d8bbd14f22f547b38b790c0e3c9c1ba88711ef10bc65ca897706960bbc4db88d71e4e15d200fcbcb01be2b7c00f85d302a90a4e510843284d72dc448384e4842f2dcc4198b7110ea1514182899116fa1fdc10b80dd07de174c0b084dd10aa20642348155049e242a10bce0f1a0201846ce8d89023619346d2838516e622a4118826b1d3e3a9c4c8844b1e060884777869b177a29e45ea829d1e1a3c7c2f281230afa1e4c6f38fc51d663da41db82931ed2383c6808b7100c236746c4811b0c9a36941c28b73115208c434d8bbd14f22f542f288331322112c77788750a8a3f141108f0300121f6c37c8871085a3de44f98a011e4e2a8c10b4293852625dc1a582ef136e3c9c160c5751f36237210bcf9b06e907f65be8b730abe112c5b888751e0607f4793821706e909ae030883304422dc443a8545051e27fc49984830eda09ac48389ff106621d451084a300121c642198a4b12da24a45a14251857e20344e14183901a18fa030c59d089634043268d9d1b4a0e1434d8b731152362408d8bbd14f21a5c3c18e0f17aa0efc0308e9f07f60884759883116fa159c0d48b711e06060c5bc8f670c0e2644777857d0f2608c475380871d763c3478f83b7145a3e6c32e8f790f4a3c9c50489b71f063e4c32c838d06361b0c2bb8f8f1efe3db42ba834b1796008c178418396fa00ac4e540618442241c5b88b7d00560cac0c18b7d00562dcc0d4849100c1060e1da8a21063e060a030c3eb16e6213c4c88393072201843ec8736820f041c5b8421796e616144f082170466012c0f242218b3a340432686971b3a36941c2869b0f062df42c48b7110ea383c7818b731b1222a40d4811b177a29e45ea83bf05823f14419854513220c141478eef181e112c7cd8de70462094409184630afa1e4c11082c1106626447078d010c9a36746d2838516e622a46c4811b04622df40d4858916e221d42a28305181e09442318fc506a603741f786690626))) (q (q (ReplayFast.packedGroup 6 0x46c14883bf008a0dd47bc8871044203f420740459a060fbc6f383bb1a2e029c53380ef17e6113c082853e80232df400f8605007220cc022807f07de051c59d8a3b02122ca416180150d4e0d944de8a3d068e058c33f814b002101162ad8b70802b00544c88b04802b007c5be8039038220cc5948203002a02545be801f002a15740e08c6716fa157400a87ed002a00e402c801f16fa268c4428b291066080c17f8b71008a005400f8041152901165b98113011a0dfc1be830917b2107c2144015803e2df417f81c1012e2dec5b88b7d003e070417f8051012e06940a8803909b62ca441982030aba051c51d89a513462cec0b388a9003e2dc45be805109b600e40a383ef0ab60d1474f89a3134a28ec0a885ff0c060acc5948833040626442ae8f27034a28846ce8f9b1466160c2bd801512222cbc4ee8045101a06ac2cc874f0d660604540850312ba2fac2db4045858234043268da5070a179c3c48b7111fe3de41a286071bce3bbc26d8b290406112c75982ff03823c0c6c480bd0326046c515829108be0fec2be8793008a297c06b40459a2e0eec753829d1d7601145e58023122d00560a8803916e2007c5be80511466160c51081a305fe0fbc2ad8a3b0bfe0acc4c8884913ca073c1af8469020e00543ee8baa82cf2dcc42f880d02261d3c2a9859b0b06060433b8a8103fe0cb451081cf112a140c4ae89dd0c8a1acc4ba81e8812f16040bf8223012d054600f8b7d05fe070429e81511226007c5be805105fe2dc40b3801f00822df40d183410851059e0e78b7282a32dec27f817f012f1ab417d40659ed21e241fd88310afa2dac032403980722de44c88b0480732de400f8b7d05fe070404b8885132200e45bc801f16fa01445b88151012e22140b3808d144210cc00488751066070426d855d068a30844ad88e509ae269457189f31402044c42f880d08821d4c44a8b8910ca0aa415389bf00961f5a01ccb7b0b0217b40bf84d7046a034c23483ef068a00e413a40f580122dc441980f5139225ac4b684a30e2e292c3534167803e2de404b8041152a2dca0a8c01f05fe2df40e082210349025e5bc801f16fa0bfc0e086030bfe0d1404b801f16fa2de40288b711322112c27183451dde3a7c2ae8f2700563f14680864d0d2e23fc43a8a211d660bfc4198f691e06054468b879d0e421a6c3c181cd1b3a1d341268a790f12073c489890f122201347cd85530b0616047bc89a50226277440684310ea60c543a786e303ed025e5bd85810bda05fc4d6823511ce034c13f821d021a025c12a816683ef0fec4188a550afa2d5c3c98f0d0c7a3c7c50489b71f061ecc4048f931f1a278453a8866839f2df400f800909c60d140158a211066070426b89a508d227cc50089a30226217c406875314960c5429f8895007e11043538181088a112421982a9054e0bec43283630a7a2e3a0e6c90316e5054600f8b7d16f201445b884e3068a15742ff8603039a054448985530b0616040d281aa82a3007c5be82ff1066070426b846902261d4c52583150a7e0604376857b02a107364818b7283572dc443a8913009a24444878a211066269408989dd10be203421886f90e9e1404609865305ee0bd20c8c58706150546053832702a21324145856f04e905b641982770ade1dda083c34516fa2dcc2af801f00a220cc0e081068227269459780e8820f02f413b856f083a1ddc22f804b121a1bea074c833134a268c251885f007e02363cd89c280cb3da45bc8ae712c2064200fc59d16fa01945b9801f008e159c0d4816d022605fc2f6858101d22dcc0238567035205fc2c08833060a28b4179822912de119c2d282df011a1d9407540e98cca1a4423385a50d5a0b7a032c1cf1b1224945be8b73035222a40b68f7b022605fc2c08833003e383c7818f27069206ac34d8f6700ca2df400f8833022605b40d58f671b1224941a4869b1e4e073c5b981a911523dec0bf85ed0b02383c0158fc513223bbc22583ef134a268c6ce85e50436241c510855b1562340c08d8bbd14f22f547cd81cd0a620804182830d05e6345c0fb84d5178a3624492869b16e622a45de8a7917aa03a42258f03003a262c08340e98fa203a401741f79b3a36245b988a90b02383c31a81f680cb01940bf85810936146443c89a51346288455881cc80cb3f144c88eef08960fbc4d289a31b3a179403283ef16522dcc0d4817f0bda16041ae86d1116a027c00386fd092e147451e81630eae128c17e83dd014a267422c84350fb2118c23a8b9b0a2a1594109406580ca241c510855b1562340c0e6811b177a29e45ea8f9b04020c14186822f04620dd47c588b309aa2f12017cb7305be1f4401785ce8403249434d8d9d02362ef453c8bd508963dec2f68f030cca11f43488463022e345c0fb84d51572262c118837483ef3dec7818f8b0dfa0dd41aa81f6839b2ca40d485ed0b0226b41198305061a080433986670cda073415f831d0ea108062c789691246247c41f8200846717b44d6817f0b020884069858f0622248c48f8bf084370fbc5948b73035205fc2f6858106ba1b4445a809f0dfa125c298851d147a058c3ab8b9b09461f6417e899d014a0f72109c1a90fd6279c47141cf96f21d9c00f41ab8b02122c28785ed16e606a40bf899104d60fbc1d388ab05d61fd4069416d82da28743cd87990945) (ReplayFast.packedGroup 6 0x1b1c2ac804f04d602441f782710511009e5be801f057a1814008883316f6001c24b8b71034a009c1f7801116e22df400f8d9d0582156c74f8d010c9a36941c285e70f12001c298854310e60d1402682bd16f601440e7890f038214e447f8eb3106618144c88eef1f363c9c7e285ff0c06112c7bc84971e06277401e8b7116fa007c2ad8345057a00445bd8051039e243c0d288331322001c29885390bfe180c24b81c1134a044c0d5885f144a1be40c08a7d13c61bb42d38260807b26940898d17101a28943a7823b0e9a07540c08a5507f620c43f7820d0afa2d5c10e810d0f263c3429f8f1f08be282415083fd0f4a20247c98f83136e3da459484b9133e1042013cb79165203740a389a51346044c4068a250a5a060433b8ac1157a07fc196816f0a490046419800716fa007c4c8801105fe009c5bc80dd07de119c3f2402780fe2dcc16d81c117fa12543b488a70d8e085c08e826b096e0fbc413401187de2dcc00f85fb152a36244928d010736179c34b869b0f062dcc454801f16fa20cc5bd808d00222de45b88d9d02360a441df85fb01ba181c7b3844b1bce159c47f82ff034a26447778fc51ef2001c0e08f030566150c793802703263e6c01e846310662de45b8887501ba2dcc2b382ad136a19a44ce82df145e02a440a8005067e1c3442d8645009a0f1416e84a3122205d201ec3750776025c68b401196e6001c4c8801f002212ec25c82d5068a2df45b98567003e070405e81d103c1004604c809513ba2dcc00f804116fa070404c82ff0896362404689251a020e6c2f3800709260254489856700a2153416782d30b0e31ac7cd8b1f16f620cc24b844116e206940088e9f1d660d1424a86970d361e0c43a89911dde3f147bc8f030106092c01e8d011b122dc45be801f000e2dec5b98875034a02346f389250736179c02080511066125c22080110132025448985670382153463580830496345c7cd8f690d2e1a6c3c18e9f0f1223fc4c88eef1f8a22a47bc861b012636741dd81fc807b0adc01e804f034e3c9c0b5815d052a0192041c58716e2159c1a2804d0382214c58f8a21014e0114363861b0106137c15d809300960c9c0e5816b0eea177c1cb895c812b007c5b9808d163e2dec5be8833000e125c2208b71034a01440088a2100120d1402085671322070421984d708d227cc5008095156622ec51486c70d4e21940528319159e12fc4df853b0096099c0b6409996f6007c5be8b731066001c24b808d08822dc40d2844b1b122494680839b0bce01440088e9f068a159c17f86970d361e0c4c88fc5115207041598f27004e064c7cd80990236367204cceb31dde3de47818291180a0192008ca2100122dc44838011086624ac136409796fa2dcc022801f05fe029c0038ad90ace070415980e30e820d041b74095808a0d04363408d803e01645be802b003e2a545b940599442000200ac1430b4100465108b7113fe241c219892d12da0042003c015000e2df400f81c100730b5c2d7880e802b001c5be801f038200542c08548802b025c01c883316f6037400f82ff002a0254594800700b228ec5b8875f16fa07042fc8147134a268c40680d707c2223c1be837f011a03a45ec8309013209ca06bc52d03f102660528428812f2dec01c8095000e01645b88879011a03a45be8007012a00e4427837d003e0dfc41980dd05fe066c1848bd9083e306a04ac01f16e6001c51080011529001e01c801f16fa0af44198b290406025401c801f165220cc10182c3057a0acc4c883ef012e2df400f86050072269400389a3101a05bc419885f028e2cec59b8a3b0ebe2ca41018015007e07b43598a21022614b42cd8abd030223140ff8502812f2dc40488467115a215204acb7b121208d42c0817f06aa09fc3a28614805f379c1dd8989130e20945458b82802323141d6400780722df400f8b291066080c15e8097003e2dcc1618613003e0af41598b7d038200445b98567004e064c30288331322118c01c89a507de051c77784511bce362449288a91652080c74f8f271f8a17fc30180151ece3c0c47f8d9d06920b042f38789000e007c15e82b316fa07045b98567004e064c302883308c600e41f781471652080c16185ff014e011453080d707be1d040bc8473068210a415b8553069e0a6a003cd1716b60a441fd857d0f2618f4003819308c62dcc0e087070b6a095c24740079a020eec04a8f79146a16040bf8a63169629fc541847d11c6062c054810d0ce600bc1aa8507016a232c1cf885b0e1a001c27a8b2f0ded025e5bd8a630469025630387a51dde3c9c78182371e1a3c7c50489b71f063e4c7cd8808808b015c04c401196fa007c01c80110da2241c5bd8b29057a00540e08a21156208ca008cb7d003e00e40848605165220cc00a81c1028e28ec59b8b3b134a268c008875f15860774375852d152e29b453782bf0be2217c30e880b0ca20dac12c82690b1214d2008cb7d003e18144c8844b0072051c2f98eef0c0e04247938fc505860af415980151ece07047818b731b1222a44928697120e156c1a48d031f361a6c2f38783008a2df400f890716e6181401c83ef028e2cec59b85f3021217fc30182bd002a07042c48a210796303c1578671002219a44da899d056a22541e080a903e61c2c0a0871d0ffd01161498a21156209ac1e587291b3a)) (q (ReplayFast.packedGroup 6 0x8b40aa82ab09ae024c0ab8913039500fe5bc8345007e070c09c891308d2135a100c20107dd081604481548403174c7c689610a56023c0aa41f783ee3db20ffc5d3056e121419b82aa83fb037c14f89e883f32de45be855d12aa12342c0848b06fe154a0fbc20715a507ce1d2810283db156c5b8410d9ba6379c2dd810c807f2de42ae802b007e0e020b6cd871a022dc4199816c821b043459141e984861b4c25141e18bda20120eec2ff0cdd06ae16881aa806f120401b41db96fa122c4c641d98bda0bfc0bf828517990756680864d020a367201ecdd31b0e00f40e741d185b215b20e7c5bb15c1073614082e0833f2f2c0cf41c38056151a0ddc33b0129059e2e982eb10f6059a083c7b1117a041a059c3d501661c4c60c41b985ea191418884091831064e2bc819283673a7c34e41ab85b20f420d3cd010e462dc20d2c43506a2185a0d1cb790ba61f9a0c5cdd30b0a26240c5419d9d662f544188087033a2b820cbc2151ded064e7c580b30966063e142825c83172edc2dd8b22830b3dbc06b41758ab63a7a0b7c55b1d3d039e7cd8b7d01ce3db426080d716f63de40a88607114503a607080e882a3032c3d886071ef5039e7b680d701ce181c065815081cf2dec7bd840b0f623dfc0458f9501cd05b6345867c82d713cc4f541039ed22de47b680d7117a196404081030635059e40d8ba282bb276c06f8a0500f902f678480bc82a3022c7c980e781ce0c6a0a6ceef01e205320a3cf931eda3dfc0a3414d853a15f4077414b9efe0c6c7ca80e6828f032c43b40ef9e06112c077414381020c6a077c79301dd041e0458106828304245578b7c826f2df42ab8c68823b087435d8462822f0c9c230841a820b04141cd41139f261a32086cbb70ec61bd2077c63d01dd0426003899a81d3022c074410781ce0c6a082c8db0215002619088db001102f659e80bc81df225c0774103871a03f63d880cb09e63de207dcf6d017903d60e081c30e5503c6759878f0d6e0fea077c7a51412022c59880e986363e4c073c6590101038e3de8f9081c30f0c3d440d787863e12065c9b70f5102f64db8f84816b3c343cb40998d2e1e1204bc7810f09025634b87828017002c3c1408d8f021e0a045cfc50f69020e7e2877281033f140c2407b81960812038cbb5046901962ae83e280c30c3c030404d81f62dd2025c20916e100fe24c8b78807b007c344402f86ee0e62006c00d06f5009e124829c803f0e6c331401181020ada004c1b917a5001e5be801f0382001c24b80090b02122c24d8b79165220cc008875f004e26442f7804b060a216c1f789a513460244233817f00fe288c17e889d043e1cd4032402796fa007c00380090916126c008804d16e221cc4198b791652127c2c084970382264402585fb11ce216c1f789a3004e01c45be801f000e00242c0848b093600444398b711066012c0138f271b0e3674160804d1d3e34043268da5070a179c3c48991089626941f7803f0382239c77785ed02fe0bfc47f8b790ebe2ca47e28f67093a127c78186030bfe2fd44388b4b043a3e6c0528d170496104450383fb0d3e28842be802f007a0d6a038c113144a087c03884290112186a038c1b30b5a02ac3ac88d10b261bba032c07105f5009e5be80070012126c41989a507de2dc4008804b007e007c42d85810382239c2fd848b009a17b44398b79093a127c0ec81db0fb2009c510803d058e17b40bf82ff0b02150c03886b909fa1f42026cb79092e2dc4594875f10e61f2c561860f147a195c25585ad1182022c34c8253031d012e439883310d62e2a008c01f16e6004416d8b7d038226441f78567138a082a01cc467158900466c489251a020e6c34d8b7111fe004468b866314f20ecc34b8783003e2df45b988a9000e002424d883309162de45948fc51ece127424f8581092e070478189910bde3bbc1f789a50896367414883bf00723a7c1fd857d0f263c9c6f388e714b2009c1dd87d90ce6288401e8f9b052d00f624b8b29106617bc58a84ed043e29fc54180b512b6216c3678b2e8073156c5b8402783820bfc0bf8a070f8a30f2008c01f16fa2dcc00380090b020704183883309162de459484970bde0fbc347810300f61a4c04e8117087213ac1b440098012009c5be801f038200e2004c01f002217ec5be81c1004e0bfc00382cf1066125c0048b7916e203740898a2503023032004c00716fa002400f8041004e124c03f81ba80130fbc5b8801116f6001c5be8491034a007c028803d068a0024419899117fa01040138873092e07044d289a30226203442f8a25047605bc3a7804b08ca117c23484d7122615342bd8587149a093c168881280970d145108b710096244c4ee8853140612fc17b808a809711044f2843313e6280443286a707460a9c154804b0fad00f65108907032e03d4219402780222dec003849716fa007c0e0860505660af416185391322009c01e8b790122051c1f7861b0be626944d1880d02de0534026846700ca17cc003801f16fa029c0ff80c315b2060415b859b026e047c08980e701c1019603280ed01e21d942824065934a268c4068b7b167617cc5bc875f165220cc0038497034a044c0f68a250a5a1acc33b8abd065a1492026c9a5134620345bc8b291066090c561852d094500f60138b7d003e264400385430a720b0c15e81c100fe) (ReplayFast.packedGroup 6 0x2de43af8b71111200944fc81e7015e1a844e7874704661eac44e424b82a60c9c211851284932dcc16a8b75000e23da105c77b041508ee5048235966207b2119c747106d05b60b68f688017089c005422986e2002a113c1050d45078e48e88a503da3e3c0f980ff076106fe0f181bf07160e3c11341b39e06112c0d883d7036502666f385bb013101ee1ab835100f60ada0d8ceb3036206cc10fc6b71161086e26c80d0841f361c1b640b3804a2dc4059896083730fac2f481b8816b02d462982371e2a3c5c22a820f0461085e3b082f8842b31545b842139e12065e759819683ab07547c7402596f600943738b7c8417059c5f281ed03860c6c07f8f8f114a16ac7b342098012101a0dec1bd176102be0578b70837b06f44908ea90651081e23282e90ae50416326810516e908065ba85e10545020e7ca808283fb3e5462241f99f2a1a320fbcf93010507ce7c9838c83db3e4c62241eb9ede3dfa0eacf6d0f7d073e75486b081173e6c04541c39f361dba05ac57d016906ce614879283631b043c941a385d60b5c395418b926a2dc208ec11d16e905ee1df80f082eb2f5419780f082bb072448a89ef07e102861f980a0804b00944cd414d965e0942086cd011b0e046c6f38dd3021904a6044815c817702ec1b6403d9ba62dd4680864d1b3a04146ed8d17034e00f201bc9ef006d0336759877a801300245ba4045819a0112077c02105bd035e0ba8236812b2ddc01180df03b900965ba8b7b10e20092037c47700ba0de409440259322112c7818eef1a022dd45b888ff004a001c3268d9d020a374c6ed8d17034e01bc04a8e0f007a1a6c19784cf17aa048c2be8793007e379c0d885bb020e3acc14e8b23042a05447cd817a812b2df40778b7480df112c7818eef1a022dd45b888ff004a001c3268d9d020a374c6ed8d17034e0254707803d0d360cbc2678bd5024615f43c98f9b007e3dec6f385bb020e2c8c754806f02a23c9c0c580d6812b3c9c5be8b7503822dec4aa85811f363d9c680864d1b3a041434d8025000e374c2678ddb007e02547bd8de70dc605fc17f85bb01a61d142fd8def020e0efc0d1849f06823024503814c82f73c0c7bd8f271322035a077cb710ba62dec0bd85810aba122c2a9891301de10a20d0cb75033e05fc17f81d9117d062e5b884e90ab606ca038cb7d0b0207042458548804b062c5be8b7b0bda2dd45bb82ff02fe09cc0528c0b0b02070452c807105f6127c511802909fa2ab42148025058a14c41d440d396ea2dec2f6817f03b2034a0c5c4e316e105165ba8d9d028905ae5bb818a82a33c0c2258896829734045b88d1711fe19f2083cd9d16ea2dc447f8106807b1c94454803c828b22a437240e99e06051206bcad31412070c1fe816b1ece035a031cb21157e018a06bcf6d01ae03a40a8860701163dec0a5414f82c206840c7834c8177008c0a780ba839b008c0fe41c394120ff45f280e8815f1a94057401f803e37ba0dcc477172e19a20d1cf8b1316134c605419f85fe2d2a0c9cf0308960c920c5c00716e905b60b58f6682cf1ee4576415d977e1064620841482af000457540218032008209cc3e500460572010c021100a2f245c2410d96460434002816c820f340468b81a70de900fe01f8b7116ea068c5b9810716f22df424585810aba174c2a981f9122603ba083cb770da6268c4d284a302072034597867881df0fb404485b309ad01f61658b7680cf0bfc40c403f807e264202dcb7713de230a01fcb7d16f23bbc01f8f2703da3a7c5ba8d010c9a374c0dd833b16e2124c6f3802d0b761e24033899b00fa05840d4816701de2de41a285d30aba05842638b75035207b416a8a9108020a645a3805b07f204e2077ce0f03aa2f546ed83fb1bde15f45708ea7046e3e6c7b48f7908963c0c44b8a0916621e4c31e8b7909222dec077819301be2ce47598103020d01f65bc803f00ce266c0f68e9f1a0219346e981bb067600b43c48de71e4e2dd47b48b731b0e0e6c6ce8ddb02361b8c7cd844b1e063bbc74f83fb0afa1e4c31e8def09223de45bd81571dde0fec2be85bb092a12447bc8b7b1ba601040e0805106823acc36384291062013c0c980ef029a2d5c03e8c0882af383c0e78ea7046e03bc44b81931412000c598818b03ee041a081cebb033d01f6011814f079d019e5bb8b7505fe2de401f84931e4e07b440c899b00ce2ddc17f81c116f215741a285d302c20b5454885c9066a0734263829900fa016c30185ff0a4227b2033cd871f363da47778e9f1a0219346e981bb067600b43c48e1117aa0fec2be844b1e061e4c31e8b770b76379c5bc8495092612442ae8f7916f62dc41cd8ddb1bde2b84753823701de225c0c98a091312037c0818ad317963aec34e8eb30d020f541d9868700cd00fe4c88eef03da3a7c680864d1ba606ec19d89031b0e0e6c26787891bb61b8c1fd857d1bce37bc2dd8b79068a2dec5b98b7d0aba132c2e984c916e23c9c7bc8b751ed23e6c01f815710f6266c6ce8f030236112c3c9863d07de04e4001898901be2edc6048ea7046e03bc44b8f8d14122aac5548b31020e3db45698bcb1d763acc1bc81b882af3e6c7778e9f07f615f42dd8b79068a2df42ae84cb1e4e3de47b48b771c220704570898d1d4e08dc7598ebb13363c0c0f5814d089618f4100889701be28240f941398ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc14e8151001605ec7598c15036617ec1a0844b00ce07047818a1109763c9c2ad818f14123a7c57383fd17660262038c5bb1a022dc447f8b751a2e379c6ce81a7041201640038dd3020e3024113802d186200144c88eef053a0544005817b1d6630540d9844b004a181c7818b7d1ece0edc03886030bfe138c7938e9f141222c40a140719a0236740058227005a16ec5b888ff16ea345c6f381a7041230c40bd8eb300b2001c6e98107181230540d9800513223bbc14e8151076e17ec22580250c0e019c7818b7d15d60b64793855b14123a7c06588b1017101662258025000a28ec5b88d011b3a002c113802d0b7623fc5ba8d171bce069c1048c3102f60bfc0338eb31e062df47088ae1182a06cc0a380590c0617fc2718f2713223a7c77788b1053a054450483fd01c63de404c891d1e122ec44ed83e50046037c3048aa70f762a743b8405996ea051c0448d011b3a002c113802d0b762dc447f8d171bce069c1048c3102f63acc7088ae1182a06cc22580051e062df402c8d8713223bbc14e81511e4e156c5048e9f00e20ff44588f79014224747848bb10176065a071cb750382160411181a08113174c5be89a70aba019c0e08b7309ba24ec16a816108c6038c4c881bf132e022409f41479a0236740058227005a16ec5b888ff16ea345c6f381a7041230c40bd8eb31c222b8460a81b30896009430380051e062df47b389911dde0a740a883b7028e180c2ff84e31e4e3a7c50488b10285051e6808d9d0016089c01685bb16e223fc5ba8d171bce069c1048c3102f63acc7088ae1182a06cc7b389911dde0a740a883b7089600943038067000a3c0c5be88f905b23c9c2ad8a091d3e032c45880b98116050c18d85eb0102008405c414385fe032c045831b010207b459880fb1ef224745a58f09050207345d8413f8d8e07fa094c4850409017e00280251312261c4128a8b0c1216145ab87a502a2022c504805f0635039e784891d013102f60f681f7028502e657381ed176202f2041cf6916f23acc2258eef000a3c0c0ce815114122cc404c87b1123a022c784831b010602e2071c3e907da0c5c2424083804a3e2c7c6852b15522aac2948609109a04fa025c1eb0f62020c025831a81ab24741fe809997ca1ec40458099063501ee5ba82ff035a2df40b484630b1206a40538c7f008a11dc242807b0879005e5be8017112502e60f68080815f02040a8823a81432f943d8808b0762026604081ed03fa05b4452405f846a0202027cbe516f23d9c3038146809702040fc8f8f02da038a002cb7d00562df400284910bf100de0aa822d0126012c251401596fa158c58e863a800b2df45b885e9000a029c5ba830d178203541438281132217e41f584a5002a013c1bc858904de00dc4da84430c7613bc5098b0a809f2de40028b7515fa06045be85e9178203540508991002a166c5b88747009e10a418182bf0cda0532027cb7d000a2dd42f48bc101aa0284012899116f23acc5b8844b1dde340432680071ba60cec016802118ca2b9c4388f790b7602646f386071ece3c0c79380af16fa17e425283eb0b8a27bc0e086d500be013c11e8154815f383c5ea83bf01e2314c31e87a51b3a04144438ae1053a05445048b3103da07cc1d880ff1f1e229448e8f09176222c42ad8e9e802b0fac5be85e91782035405080070502029c1868287004231945b984dd015e159c1038463170a2ee422f865f0e8211e44f3801514bd02862f488f900b608fc1fa84a50b7100de0538b7d02ba028401b81b880bf02840d740058b76379c0128b790c0e3d9c7818d010c9a2df45b88d1711fe002434d84cf000a2ddc70785c317aa2dd40038dd3110e2b8409189911dde1b9c2258f7918a6017c0838b23039e02e41eb8b5702a20edc3d28b710896383c68088ff00122ddc0038dd3110e2b840128b790c0e3d9c78181e91d3e085c7848193166207b40f983b101fe3e3c4528f27123902e62dd80051c1e379c5bb8b75000e374c5b88b7d1322041c5918d0111fe345c004864d0b861a6c2678bd5110e2b840918f031dde112c62986e71ef200945bc86071ece0a740cb81511e12064c1db80cb166207b40f983b101fe3e3c4528f271239017e6808b7111fe345c004864d1c1e170c34d84cf17aa16ec6f38b77000e374c4438ae102463c0c777844b18a62df43738f7916e6362445483b30d02017c793844b004a2de43038f671e060a740cb81511e12064c1db80cb1662078a057cb7d16e606a42b384dd07d617144be81290fa22ebc0d740059a0219345b888ff1a2e002434d84cf013216ec6f380af1ba6221c61883bf16fa2dd402c8d87029630240918f0313223bbc2258c5307d617145b982ff00ce07042f480211ece2de400283790b1209bc2a68f2701ae156c2b1863d02a23a7c50480e7123a3c2410b8d9d0ce205940a9898906b2024c116828c800b2de45be81c100b22dcc2fc84a71442102c7bc83eb0b8a3bbc03385e900422b9c17f85bb004a181c7b3829d0e8e05441db87a503ce000457583410852188c17e804f09c22e141168155000a024c11e82150fde26943ad80b883cf3acc5be8b711c222c8c793855b032e282474f820a80b30bfc19a8059152902be2f48b7d04922dd400381c105fe23e403e8c0d05b2093c120818102f221140528429035e269417e81370496) (ReplayFast.packedGroup 6 0xacc34a885d0b4d0136014800b16e601ea01ac477006a1f44476809d016e12141b0401596fa00a479386870016112c7088477004a2de43038f67000a3c0c680864d16e2379c2dd80a7060212844e38f7916ea07042c48191009a00542ff89911dde36741c48c7f07fe01ec3388105044e06042ad8d87099e170c74f811b17aa0fec05a863d0f4a022c18d808103da2cc4504889701ae08c45708db113122a2c1158887044a06945c38dd30be6117c44480dd11fa1a14421871313de2b1c63e401596fa00a45ba819100ce002c02e85890382271c180847706f223e403e81ab079a0d441ab805b02f2084404d81370a9a01ac00a404d8052002c5b9807a80532de40128029001600145ba89911442112c7778d010c9a2dc447f8d1700121a6c0038dd3099e2df42c481c10b62181c7b38f031bce16ec17f888718620efc02686030bfe138c7938e9f020e19c41fd8c0918a6035c31e81511412032c045831b010207b45988f79033e068452c88e302fe17b4110898f01a20f240c3850302be2a9a026cd010c9a2dc447f8d1700121a6c5ba8029000e374c26785b10b76379c4438c31077e002c152800516f226441a082ff004a112c77786071ece2df41bc8f030cc23c9c2ad81071d3e30241fd823718a6054431e8a090196022c18d808103da2cc47bc871f144500a67088b7d16ea0704680864d16e223fc68b80090d3600945bc86071ece002c0028f031bce00b42e185bb05fe2f542258d9d034e08245708123009a26447778c5300ae180c2ff84e31e4e035c74f863d02a22824065814301161d8418d810d010207b45988f7912aa1c7c5a58a630482091c052883d00521fea02bc44b1e0638446808b7111fe345c004864d0b861a6c0168bd50b762dd46f38d9d034e08245708123000a002c02b89911dde314c0268d8705fe019c5be8589038200945bc8a3b0c0e3d9c47c894300fa2d343e782d90c3e3c9c2ad80d70c7a3a7c0a88a0902861d841b6810d104a2a2c3af89cf0b5a02ac322869f10c60d1c132404d9c2234045b888ff1a2e002432685c30d3600b45ea85bb16ea379c6ce81a704122b8409180570016112c17f8b7d038200945bc86071ece0de40028f0313223c9c2ad8eef01ae314c0a8863d1412032c045831b010207b45988f79009a238c1de81f080af002c2258e111a0219345b888ff1a2e002434d802d17aa2dd42e18b7d0b1200945bc86071ece0de40028f0316e6362426e88a913220ecc1188f271dde048c06b8c5302a218f450480cb11da022c18d808103da2cc47bc821b03b901165bc85d316fa15740e08b7309ba1cbc49d82d5120612540948ba280833c2406a401796ea16040ec87450916088c31384d105bd002e02c8b75002e00fc0038f271ed2112c7818d011b3a002c113802d1c222f540bd8b79011226447778c530c7a019c0208d87023621c47bc8de7020a3acc5b8855b1d3e20c4041805f173101065be89a71322011200bcb7500b221c47bc89c716fa06442dd80671a023674113802d1bce002c0828eb31e062dc405080071ba6221c618817b13223bbc225868718a601c41a285d30aba269c0208139008a10a45b98d8710f6046c00b85ff05660ac4793844b000a3c0c5b8855b1d3e20c45ab815114120ff404c891d1e122ec44588c09176e36bc6d8822b06b222e41128b870e260f6460c401796fa1a1c4d384290aba174c1a280a705fe07045b881d115d6165c00b87b705a2197c02b847308be288408c879f12ce05c404981ca80e32dd402c88711ef200943038b7d014226447938f671dde3c0c6808d9d0016089c01685bb1bce04140038dd3110e30c40bd844b18a618f43d289c70322019c75980b90bfe02bc03840b996ea01644e380a10bf621c47bc80250c0e2df44c88f271dde3c0c6808d9d0016089c01685bb1bce04140038dd3110e30c40bd844b18a618f43d281911d662bac16882d913d201c2050cb7500b202845be89a71a0236740058227005a38445ea817b1e4e00144388f79138e0644033810503823acc7818b710ab63a7c41889911dde112c1a2868718a602e42ff80af16ae054450483fd013224747848bb1116201146c3811b046236bc6d8822b043a08945c3845f0a7d01165be8687085215740e082d5008a0584363829903fd02e65be801700b502865ba806700b22df40c889c7014217fc4c880af10e23de401286071e4e3d9c7778f031a0236740058227005a38445ea817b0896314c31e87a51d6601c2057cae713d2049427340a19ece34046ce800b044e00b47088bd502f62df402c8b751e4e009430388711ef2271c0c881c11d663c0c470807d05b227a44c88eef0896314c31e87a500e33c9c0128607000a2dc42ad8e9f011620c418d8b57015d01662dd8d011b3a089c0168de7001604145ba8f0316fa2dc468b81a711fe0824618817b00b22de47b4803f01c6001c7bc8e1109c626447938e9f1dde02d431e808280b334046ce800b044e00b42dd8b7111fe2dd468b8de7034e0824618817b00ce3acc0028f0316fa112c02c80071ba6041c6048c1503662644777829d02a201c42e980e31ef2028415984e31e4e0ac474f8a0915ce22c41fe8bb11e12247404c40a196fa01c40718f7916ea269c2dd8d0116e223fc68b8de71b3a069c1048059000e374c0838c09044e00b461880051322)) (q (ReplayFast.packedGroup 6 0x2642012cb7d038200945bc8a3b006a0b6c0148ab0806b0094510890716f228ec5b9860f12622792014cb79165224c43e5860f15e100965828990802f2df408488f080172cc406580bc800f112c781827902a228241fe8bb101cd00160028b71000e05ac01f8d010c9a374c0dd833b16ee383c7818de7005a16ec5ea83bf002e1b4c5ba800b10e23de44c88eef089600a46c3839b110e2b840918c53006e17cc01e883b165e3c9c01a8b7110f6009451d804a806b3a7c11b8035112e01145048217008100d67938005000e2ddc5b880170da600940b5803f007a20ec5978b7500160c3440c88711322112c7818eef1a0219346e9833b005a06ec7078bd5077e16ec6f380291b0e0e6c4438ae10246314c7bc8607046e225c50483fd0f4a022c18d808103da2cc426b8f6707de00d201bcb710ab63c9c5ba800b061a029c13981731322112c7818eef1a0219345b88005000e05ac6e9833b005a06ec7078bd5077e16ec6f380291b0e0e6c4438ae10246314c4388f7916ee005c369803f004a181c74f8237112e28241fe80990f4a24740458f090636085c04081ed16623d9c2e98045006e0fba022ce0f1a0226243408d9d023500a65ba800b10e2001c5bb8b71002e1b4c43d802502d600fc51d80290be600f441d8b2f009626442258f031dde34043268005000e05ac6e9833b005a06ec7078bd5077e16ec6f3803f002e2dd400588711b3a04144438ae10246314c793830d004a20645be81a91ef2181c74f8237112e28241fe80990f4a24740458f09063602040f68b311ece174c2138ae7176222c47598379008a0ffa025ca1f0a82268c03189c1104213e44ab4045881207c201ecb7714261e6c25140299e4e2dd4005830d014e09cc0b9899108963bbc4388f79000a001c5b8816b1a0219346e9833b005a06ec7078bd5077e16ec6f38f0316fa00845738d9d020a221c570812318a600a40b48eb3053a225c50483fd013224747848bb102de22c2014cf270896029c781846300523acc14e889714120ff404c891d1e122ec44588e9f0a820fbc0c44029814e11dc0d2400b96ea00140038b7716e2005c369816b1a0219346e9833b005a06ec7078bd5077e16ec6f38f0311fe26440f48eef007a041c74f844b02462c8c11b8c53042e225c784819307fa002c22580210bda3de404c8f271239002e0058d870052206439f879b094500a60038b7116ee005c0b5803f16ea1b4c0128a3b0052109c010856f1076268c08184a280532dd45be81a9000a001c5bb8b7102d600fc4c8844b1e063bbc70788ff002e00f4680864d1ba60cec0168bd503d23a7c11b889703760efc0918c530b76379c0838b23042e064c1fe8f09004a181c5738f27123a038404c808b1ef20c6c04081ed01f606147b380e903b60332005c005000e2ddc5b8816b007e26442258f031dde383c47f8017007a34043268dd3067600b45ea81e91d3e08dc44b81bb077e048c62985bb1bce041c591821703260ff47848d9d1a2e2dd4012860716fa3c9c48e80e10132022c7bc831b010207b407d81851ece03a4111800a802f0fbc4c8844b1e06001c7078d010c9a00140b58dd3067600b45ea85bb1bce36241cd888715c23bbc5b981451646073c043889703760efc0918c531e4e28241fe8b7d16ea1374014830d1032118c4388f7903520094022804b000e005c5bb883b10722cbc23484d6809725f451582df05560d1427381270ba2013c486891d07fe084a00bc02916ea0c3440c8f2716ea00a44388f791a021934003816b1ba60cec01681bb1c1e2f541df85bb1bce36241cd888715c2048c78189911dde112c6298b73028a2c8c0e78087112e28241fe83ef1e4e0c347778b7316fa06a426e8567004a0014003816b007e28ec30380450ade0aac011897d08ca117c48681e507fe0e8475981970ef603a40b38016808b118c793844b1dde001478189b5032e3c2448e8098806b174c11640299a0219345b88005000e05ac6e9833b005a06ec7078bd5077e16ec6f38d890736221c57081231e062644777844b18a62dcc5ba88a916fa1374012803f0c0e345c1d988ff0d02073c04388971e4e156c5048e9f07fa085c784891d002e03a45f6401781c206140fb804b06363de4040814f02263d9c0ea40159d6630540d8400b91720dca003cb7d0016001c028801516ea0c1c005805d08ee2df40e08007144e0d142ae837916e202244d38191014e271c4f784e3090e12bc08c81ab0e36306200ac015007e2dc45ba80050016001c4c8804511123bbc7b48d010c9a345c47f80090d362df42c481c10ba60d142258e110aba0de47818de7005a019c2e182ff17aa3c9c2ad8e9f07f6314c31e83ef1b3a005c0e98f7901ae05445048b3101fa191c04586030bfe0c6c08e8081082e07b404780b2802b0014680864d1a2e2dc447f80090d36002c0038b7516fa07042e98345089638442ae8f031bce00b403385c30b762f546ce8017034e3de41048ae10246138c79389911d3e3bbc4c68237016a12d40a880d114120ff404c891d1e12085c00a898902d2083a00ac2ab07dd001e00a8b75000e00a4183800b00ba2df42c481c10d0e0a9423b802516f228ec1bc8b7100ce21c40538191138e0464026887b07120ffc0c0811100d6069423185f30b3e2a7c06882df006a0c4409388fd0c76194c415854d0c92) (ReplayFast.packedGroup 6 0x181c012406d9bce1e42008c88700210116096812b008900465708c091c1e00445db406180c20452035c2d7031501364cd83ef087e0012025c1990336128a012c7a5046a0094011808a80931624037403d965e013201ac3ef006900de0068b4e806b0d1c4d48a2a801f374c0074025804a0c6a015cd9d16ea01046e98370801b003401f40258102008e5be8071133600945bb802300562c2c01b8dd31b3a08a470783711a2e133c5ea817b16ea01b45bd87471d6616ec793806b0c0e3de478183ef134a264457b8eef0b8a024422584db08ce012c3cf8c531ece18441a3863d0f4a01247b38eef1c1e0dc42678bd516ee3c9c5738463007a009c01a88b11d3e241c5588937127213742ed818280e300144cd404987ce257c4c98b72807b08047078ae11bce221a01aceef02a22ec401e402b806a03045ba802b018606ba01ac0051335008e01180051335008e01b85bb004a2ddc793806d16f601ac51d86071c1e3de40158b75132202440248b731b0e266c2f484db0bf20fac137809f134a2c2c57b89a3101a176428f81a31a06182c0a98f671dde112c7818dd31b3a0dc40168bd504520efc6f3839b110e2b840918c530c7a1e94573811b094a17145ba84451172228434081cf16ae05445048071038a030401a8d17037a008a038c09116ea1624341811d080a11ac3cf404986f200dc04885c5177e0a041738169078e18dc01585bd16ea06a44cd825f01620122035cb79092200ac2fc4025807e00ac03884a5094e1894012891500d62102038c02b0bf10096063802480db00ac24d8394806f00dc01f406b85fe2dd2030c0f70e3603b2010c04105be01dc01085d70406145a00bc04113220f6c04882d707de23a42618a3104b62de414082830ba2000403f801308ce10a4282806902420ebc2ab80168027180c0308a2f002501a60e08091085200e419c862514f5016e3aa838680ab01a403680f680232dd40088b7c80a3015c1f78418809717141f58418802301444c8804b012226244c3846302a62c145bc846708ae0b5c6d780010022189401d878701ee07d40f780ad00f209f2028c991009602444c4898708c6054c5828b7908ce115c6d88daf044a08ac45c8ac5067e1e7c2e585d100a2180c5c383d90002119c2428625081a00ec2ad890080a30b5c0e080010c4a203a025c00513350126238870e803f17cc01040118c4a1214008401385ae055c446400f8432012a005c5bb1bce374c2f0833b005a0142000c9a50002119c510800b1322003416b80910c520c2459789e507de268c026802f0572003c0058309165e24e4026400f80263a7c0078e11001a374c4788d170bc20cec0168bd50b76379c0008a2106122cbc4f2800b1346013436d8d0305ae024431484671322266c1f7897d114200244438ae10d5e3c0c2258eef012e0efc1fd8c53005e0ae402480eb094619b43018f270c5a2d3c7b381c90032037c0988135026601ac386863b0152149c310862b1b0e3acc7bc801e802725f458986150201003e233800b01220c2416b85af001e06540cc8911005e18fa007c3090945002e0e4800f00262dd417f8073001a07245ba817905ae0bfc2338dd31b3a0dc40168f2713223bbc2dd8de7012e02443148b4f1ece181c0058b7505fe119c04881c902fa2964471803305fe05e43f781dd048a02fa005cf79001636741b8802d0b76379c1848bd51862384444383490f36128a005c3bf07de266c3f782850016268c4d28d9d0b76379c6e9805b101a38444788ae11a2e01c2005c12300160a745628055136501ce5bd8a230b02034a038c201110d01965ab86c9150a087a005cf0302a2112c629800a80c72694406400183920b5c0318a21000222345ba4063901e2dd202fc4cf02e9016e5b98567036d016606c82628083010401f40578ba607ec20140518642077a027c46712fa0fba026c50b057d012e2dd8c30808b2dcc5c389e70ad60792020c00d02122dda01fc005133500f65048023006900de0068b7702122dd201acbe503da22940e18f8f01fe0c6a017c18b0db6135a006c00d16e900a60528554804b0fdc04240239e06112c5d0400b941218f4005400d801a2dec5be8c7305fe07040848023093e18941664023801a2df45bd85810bda05fc27d81c10341007e31e8b57000e05444588a0915c2002c00f8f8b1f1a22bc55b8b66802f024407c85cb022d00365be8109004a003444685ff0c06159c02382db08ce0bfc0e083d3027605e43f781b70242149c0f8853d0a861c440eb820c801b00a45bc899b08963c0c30381411ece3c9c01280731d3e0bfc00b8d170bc22df40848e111b0e0c8434d84cf17aa0fec0068eb3132220c47778c530c7a008c03f82ff16fa07040848f7912aa0b34064819f1446091c3fd4023801628240a882d700ce2d5c47c89db07ca008c06f818d012a182430185ff154e1eec0da874a801b00344c88eee801b00940148b7902822ca451d899b00fe003401a8f7916fa0de474f80730212384400b8d170bc2361c190869b099e2f541fd8b730ebe112c78186071ece3c9c2338de705fe0704629863d001628240a88237132200dc16b8091059a019c47c803d0a62019401783470ff6095c3cf403d97a2228400f8d0301ca036c2738620806f04247088778806b2df41bc85890bda0d7451185070aa62a7c4304029960a))) (q (q (ReplayFast.packedGroup 5 0x1e6c3368243007a0244225814d1d3e340c0518009110e30c41fd8c5300de225c11b8ae11c1e1f04035401996fa160400e801912aa00a40e282fa802300444388b7a802300fc4c88467002200fc5be830d1032029c2c4805d08ee021421284e7023201241ab8a1b0a2100465be800f061a206441c883b165e02441f789a3010a128c21284e70072141426e80530f362884336803d0022053407985870af6212435a8131021e23ac1768326802300fc597846701222df433682430866053433a89011436033a007c01f0022003c0bf804f04f6185401f8b7d09ba003c0bf84670122160403e401f96fa020401f8467010600fc3a187f516fa308c5b985670082071c02381e508ce0bac038830f0ac21f444c883ef08ba174402284e6802317b4007c0310a3e206401f804f16f6021c4cd802716fa1624018851f001e00fc5be804b08ce01040488a3b1562090c49880630946068c02d823912be0144010400f9d3e3c9c00f899108ce01040488eef00f60b7c1b38d87001e014411c400f9b3a003c3cd84a2801f00fc6e98925067622e408584cf05be010c051844b08ce024478181a30112345c5ad800f07f6314c0378151002208da028c18100f9007e01f8b7b1322119c0488449003e0142018c03f16f62df44c884670122013c5b9889909ba056c16f8463003e0142013cb7b010e28ec0278b7d00ce00c42b7805f16f600c402b801f007e01040438991134a268c4068de713360fbc027806711422df4793846701223bbc03d85bb1ba60b7c28281a30112288468b85e1067600b40138a130a8216bc03f800100aa10a403483aa80bf137407740278bc20cec759844b1e06340c07680090b5e221c7078c3115c2017c0138015011500c601f804f00ce22845be899b1e4e3acc4c8844b08ce01040488f031dde01ec6e983ef134a268c300850500ee20340d180891a2e178419d8031007e021c4cd89910122119c4d289a300ce0fbc3008b7d00ee20343cf8a1300fe000403440319a0600c400485af099e383c5ea805f011d022601f86b50c5e0314509406793362644777807b0112345c0208dd30bc20cec0468f271d66112c781802d00ce383c6ce8bd504020efc078808f80da314c013808b82a201ba044c30d014e11b2043c991007e2c145bc4085807e119c041404f807e2644027408387de26444be40818a3e137203eca3910fe03d4332407b9322266c002402382b2125449f400180460002003c023000d001658280048023374c6f385bb002101e6036823680ef2dcc0d480050122011c5d384dd02a901ce707806c80e32dcc0ad8c2680df3d9c50483b7004b3de45bd8b791ece) (ReplayFast.packedGroup 4 0xe5ba803f00062de45828990800700fc020800f1ba6004468b85e1067600b42dd8de7012e000c0058321077e00144c88eef0122119c4cd8f030896314c091801900e500160018005132200fc0088d170642003c020800b1bce20e42dd8dd31dde0244233899b02a2128c00c8e0f00da08dc03280d71d3e073c6818243185a2c8a002c0051e4e2822002c3fd0009000e01f8d8700820b9c007883b10723624626863708ce000c003846316f628ec0258af5010a00d40048b270f922ba200cc03f009620e441d8b2f05ae16bc42e802f00790026406803c800b003c41c883b189a0014012800782fe000c007883903c217b401f80911442128c1f7866d02ee00e2002c00f107620e462680051335000e01f800300320bfc1828b7d09ba007400d8011001e20e4510846709461e6c336861901221c24097887e8007266c01f80111442003c41c883b165e05fc7bc8181003a006c4508b7d0082137406f89890006374c68b85e1067600b46f385bb1e063c9c32a84a300963bbc0028aff0cda090c5bc814d1d3e23f468180a3045e002442c88871c1e3674618806d0e9a0fec3578681016a1d840034019807e007400d88a116fa010426e800f1ba6004468b85e1067600b46f38839107616ec00c8b2f08ce266c7818f270caa128c0258eef000a)) (q (ReplayFast.packedGroup 3 0x1fbc5bd817900ea18941c18569023e154a003ceb3002a19542338c151dde01940a8806f007e000c5bb82d716ea20f406380c90bda00fc0018b77001a0b5c5ba88f90bfe004c0e082ff0122288c471847d03b2087402c80330a7e0b7c09e81490c85001601f800316ee0b5c048803700020b24312833d08ce195446c4001807e000c5bb800d1ba626445be88f11a2e178419d808d1336112c7938eef1e06277c16b8e11005a2f541df8b75107a119c4838e9f07f6314c000813b000a361c0a8832100f1001601f800313222df45bb809100fe0b5c233804d00de255431282b705921e1c01d8060800300fc000802316f1) (ReplayFast.packedGroup 2 0x7e00040018b77001a16ec6e98e111bce025c5ba8d9d00560bfc0168bd5077e2df447880051a2e3c9c100899b00da3c0c091844b000e00fc000800316fa2dd45bb82d7107a0bfc0028b7911f217fc30180c7038202442c4867114420c8c4f283ef002e11a4515872702c600d420c8245033e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000808800000404000840000000000000004a0200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000808800000404000840000000000000004a0200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000808800000404000840000000000000004a0200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 85, 87, 90, 154, 159, 174, 182, 207, 211, 219, 234, 243, 250] 0x40804000808800000404000840000000000000004a0200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc217c2d84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x102a03) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1722dc5a8b3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10f1d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2981b) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc59833) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3346584d)) (.fork (leaf 0x10c16d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee39c6b8c7)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb5563234)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf21642a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62d459893) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2cc4a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea394628a5)) (.fork (leaf 0x10e195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x106a0b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x110197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11b806)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1b21842c855) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x17a2844e81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae12423843) (leaf 0x110a1f)) (.fork (leaf 0x1762bc568ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x10f18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f1a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb6565234)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a893) (leaf 0x118629450))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c436831) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb4561234)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ea1d42a835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19231c62889)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13e23c4580f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1161b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1be2844f897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x14624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x114195) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1121cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8569236)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21642a819) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1422744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a23346588d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d459835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde19c2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10e18d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842c851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c698c7)) (.fork (leaf 0xee19c2b837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb5d64234)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21e42c855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822fc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11a804)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101c7)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10e1dd)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2dc5783f)) (.fork (leaf 0xce19431843) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x18622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10f195) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x17a2744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b875) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1622bc568ab)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb7d68236)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2744888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x114a27)) (.fork (leaf 0x17a2744a81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xee1cc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1101b1) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x10d197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb6d66234)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1b61742d81b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc2a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xde1b435863) (leaf 0x12681c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d459835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x18624c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1131cb)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45588d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee1548a8485f32aec17bc6c70f8d0b8e48c82e285eb20645e5881e85e7214430a866885d31e543c981c885cb20bc30a864a85c7245c0e4418983122c52170c64b1756192216fc997130a107216dcb130e2a2eec38942d795622adc594414b8296073a16ac82f05750b3e4468a9f13b90b2e48e87950c3a1712164c85110310b1e58b878f15761f1a162c91b03910b0e58e82c117020caa160c32f16390afe0f1853e857b220447242bb930a188c32542b9962a041c26c8210856b2c5c55e87c685672a9454342af87da0fa40e642ad83062c52155ca8d17ae2a22154c9c5138e0722151c94305450a961bc837b03890a8e4a281ce85370ddc1ba81c4851b3e7c7d74213842637ea145c2131bf10a261098df6850f084c6fa4285842637ca0f4c1e91a150a0e0f48d08850307a4683427f83d2341213ec1e91a0507c60f88cfc84f707c467d427983e233e213bc1f119ed09d60f88cf483eb07d466f427383ea3372138c1f519b509be0fa8cd884db07d466b426b8016333a134c2291909099e1148c8284cb08a46404263845231fa130c20d18c5085610a8c5284bf0854628421b84363112116c21b1885081661a822d040a309a12ec22d1845096e1b881c484b32c7426b825785e20ca2129c7570d4e1c6a127c6850d0e2ca2126c88914262782125c889142622c2123c1d50b9e242c2e242439c1e3844111c2f31639084e6f780011be108460bf8b14840f316c04c8c5c814717cc0518b1683eb334c0eb8cd483e333c467981098d922c5408486cb162d07be6708b5719c507a667f81db1a0103166618cc116a2327a005c00b196232fa005c243018a08a4643822518f2088c634821518b207c40f781f5040e08440f4800b1f5a3eac5f4400b80162fda0f4c1e9180908461088c0e840f081c60e41f583ea30b20f7c1ef187907c61098c4a818b08a4112820d042a086c64d8c9d1916321463a8c7718da31946298c45048e08140f88c25184e308460a80c51825091e61a86631861090e1148225041a32b46578c9f0482325c6428c7718c6316c5a38c5c8483327c6448b4f191508b61168c1103a2304a116c1f1182908a663d81d918f90896106822318cd08361128229041a08140f88c37187230c46128c27184230540618c128453086c6234225842a3152111c2230436084c6244223842a315a10dcc3f0006310210acc4d03aa313a109c1ef041a30ea0f7c1f503de30aa0fac20703ea306a103c211040e3032108c21104263eac7d48be68427002c5fa421183d2300a106c1ef040a30a20f7c1f503de30620fac20703ea302a103c207041a3ea47d38be4841b002c5f9420783d23002102c1ef03e2305a0f7c1f503de30220fac1f5040a3e9c7d28be2840b002c5f841f583d22ffa0f8c1ef180e07c40fa8fa31f422f7a0fac00b17d907c60f48bfa83df07bc0f88fa51f462f820f8c00b17dd07be5fe81e9961e2fe2005cb0b17d500260048b97001507960048b950015078e0048b930015077e0048b91001507760048b8b0015001e0048b77001500160028b39000d076e0028b37000d07660028b35000d000e0028b33000d00060008b310005075e0008b2f000507560008b2d000507460008b2b0005073e5888b0d164907365878b0b164507265868b11164107165858b0f163d070e0058b07001107060058af9001106fe576800a836b2b9c00541a7959e002a0d2cacb0015067e564800a8303294c0054171949e002a0b5ca490015056e457800682af22b400341559156001a0a6c8a9000d052e45380068293229400341479146001a0a2c8a1000d04fe44f8006827b21d4001413b90e6000a09bc869001504c6432800a825f1b7c003412d8dba001a094c6db000d048636c8006823b1b5c003411b8daa001a08cc6d3000d045e3688006822b1b3c00341138d9a001a088c6990005043e34b8002821b1a54001410b8c16001a082c609000d040e302800681fb180c00340f98c02001a07bc5ff000d03a62e0800281cb16fc00140df8b7a000a06ec5b7000d036e2da800681b316cc00340d78b62001a06ac5ad000d03362d58006819716a400340c98b4a001a063c575000503162b88002818715bc00140c1800e15b400240bd800e15ac00240b9800e15a400240b5800e159c00240b3800e159400240b1800e158c00240af8006158400040ad8006157c00040ab8006157400040a98006156c00040a78006156400040a58006155c000409d89de002204dc4eb00110236229800881130bfc002408785fa0012041c2fb0009020617c800480ff0bdc002407d85ea001203dc2c7000101e6162800080ef0b0c0004073857a0022038c11d000901be08d800480db0464002406b822e0012034c1150009019e089800480cb04440024063821e0012030c0d70001017e05a800480bb02c4002405b815e0012028c0ab0009013e0538004809b0294002404b81060002024c0810001011603f8000808701f4000404180f6000201ec079000100ee03b8000806b01cc002402d80da0012015c067000900a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x2c5208fc1db023d05a60b48b1289cf058c5894075800601d20afc15f162513860b28b1282cf059c58944cf83ae1a6a117c22f162d08c61188b16846708cc58b44cb8e322c4a264c7131625131e4718b1a898b1c5458944c391ca2c6a260c1e515d112f64748b1a86630cc458e44b986522c7225bc00915e112ce40e8b18896307542e2449b903e2c6224bc8191631124640a8b18891b00242a6427194622a8c4ee4047808e2c6c2c78b12843709c410d8ccb198219fc661421b9962086a06fceb301be3ad2243cb19102e2efc40d416182c22c4a1fecabb0f1e0ff2241c82b0baa193a240cb150272040410843158b120c5223dcae1083111de6a1875f1a89118623081c4886f10dc619421b843632e2214c4291ee511962148f70840f081c62f4415882a31ba231c74b16290d964738b1a830707541b2818288ab364c3ee8d9488a71d940d881cf000a0732228cdd504ce374a227cda11b46364c6ca8d8716e635fa225c7c7162d110620c8b4d084510fe4288814887b18bc40a443b9052205a21cc4e11639061e0c38b14883f0d5c20f4381962e08dc119432d884e110421142b5962e17c415a427389be0494257426b8b062392133c8571631098622582418be219a2114cb150d8e0e02112c0f5071108361968b1c83eb07442bd40f581ea1abc58941f19216241c0e441ef87d60f9c59341e99cc60d34732400b83de09cc0f481f1042a33bc0fa826704c2002c10682250452333c668824104d6322c661863918b909ae6318c7704d6322c661865718d909ae6428c73190632646548cb1197509861308c9304d60314652426784d603141338ca9197a002c6684273826a34620f7cd2d1a5609cc68d81ef1a3909ce10a8ceb04f60a0c132c1351a2d08561398265043632f410a826719550996666821b196232e210dc215194e32941208205191d085610282611929081613284390876085410d8437040910ee1038c60887310546384437963a10dc618859f185d10de58a8c3100b230ba21acde1000e378a219ce1d000a387a218cee706363ba2215cb1b1e8e28cc7a244299ede2a8c7b644219f1e07947c842699f2e00247cc426784c232641348415044a31d2130c2670842081c1304421882a31ca09acd0d026a343458c86ef1a1d04d658981351a1d08ae1158b16883b2c5c363884d0f9d0ba617482c51509105663580a318d910466608cc30d261a340e7440f962e1b1c42682c68307023c042417f963622d44c2858111c9019658a817f00ca060a206cb1b130a2c6c2c488b311c9102e17582cc881324241ed4407921e17342e2440581ba073a200c9e1179e278a07fcb170a6603fc1cdcb1707360ffe04f81cc81ff2c5c07f83a287fb2a145e98a8c84b70db412d4235846a2c5a1fdc8510cd10fe61ec808107bd0fde38b8b1287eb1bbc58c43f38cda0eac1f8c679039d0fbe0db81b903890f6e54f89b7151d0f4e419829516250f465a48200879f2c4c09283cd962603b40c68166879708e407682028793145411e81fe878f06e404240e3847206dc0718202878b11cc23881c4878712d425f8b26877f2c7418d8330877723d447f81ce875719b407b86688753142c22e8502874708e4119439b845608c40338399847607321cbc68f0d222ca21caca151422283c50981cf0d121a2c594438b9e52285c795438983fa2d0c10043818e922c52180c52b06010b1648e82c486ff2c643758797102d0d4e3c6878b065722cc0e443239eea14dc7bb4037963220bc01b42df8fca1f7c59442c39632213c3c7881a829720bc40b40df92a225340e7403796321b9430a885105e900ce5ad818480630cac58e402d8702008c1bf802d163a0b04161832b1482088c01886bd142a052a018cb1b00662c4c51883810062214458c403180660094018803700060dfc1c08b1306a62c6c16f8323039e26dc06f42e19a92357a08acd93047e365206fcb1b00662c4c011802d06fe00dc012803105be0b04111835305b60744170800f07122eac06f8b1b022a0cea06fc0df06f50e26589835316360b7c326861706750c8e19182e0870719ec33e831687032c541bf802d00460c921bfc44516390dee58c86e5103d0de623384d70945043e520836881bf037c08781c8823b2c5c42c85eb0f2a0be2089cb171626044c08e87ce86d71bac351869a86d3128c5c684a686ab3d640ef8f5a86a720bc58c43519d660fbc75a434f9636146c28e89b70d52073c0a6888913c90cf65448bcb151d0cee20e8b8508310ce67438e9a83bb3bcc0ee8ef4863f3de418f433786de106219ac7d1162d0c2e1858113140d0c8e081864d0c2e0c8a197cb190c462b8440d4325963a137c195432386ae106217fc2ff1f050c7e17f8f80863b28445078b288637113c58e43198c2e193218bcab5155e2ca2189c3130cdd053658d814d02ae238a18ac82f0c2a1932189cb9f0ce10c4631d863f0cdd0c3e589871702361c52185c30b1625052e5018bdd140d0416082814a823b04a408e87128297052c0e7411382262c4a17cc2f9162d0c3630885c4861704b4090871282ab1aa40e7414b9636052c0aa88e286131e0434d42f795860bda183c3b316fa0ed20a5c10502950c1658a84df05590c0e79484971e550c060dd850285ff3df40f18f7e822b22cc48d887d10f5044e08981150e250bf63cc87970391)) (q (ReplayFast.packedGroup 6 0x2c5a319c0bb017e0712314c9e3055a035406c84c88c4b08bc5ad82308c37072430181f48b7f16fc0c346138d7e1492308c6e51041183e21c84a689cf2c4c2738b5502d1183616e83e9076d182e37a84908c1312445de84f08c0f16040fa406181160fbc0e2806103f50f4e1e984f08c0b2c5c11c80fb0465180e37986f10391180609581c48bff0e54156858502c917f605186688bf71c4438784008bf31bb437581c886e3160c0fa408b86e202ec04545f7962e08ec04f822e8beb174c33b864e8be718bc4c085d30cee20bc32745e393ca278c44486ab039d17864bd89830639177e4dc89bb0391177644185048bb70494589882907ea126a2ecc5e70fb2175e19a8bb90a3d17262958537150917160cb819d055d0ab65098a15039d08d60928b1307ea052a119cb1704662d2c11a4033962a00cc15645c38a1e2a8c54345c1894a2d9c256446188be11822dfc2a705622c9a2dec5b10746024c18345bb908e209417a4123807202fc091802e8b7303bc0b345b785b20b322dac267092116ce423882309e116c60c68191055d11be0938490853b0a74278446d88de11b40e2415f82be2d7c0b043a3831a06440e6408b8142022c1d145af852a0b0a2d6c627096116ae4df89c1039116a64c38b1a8b4f0d4476045a596321bcc31b84908b4723d458d45a19e1a3c72143cf031dbe0a1a2aeceb91d95154e7478ea88aa33a3c751454f9cd239fa2a6ce3d1ca510d671e8e58886710d4219454b9b3236ba2a4cd991b69151e13e8d828a8b35b46c145439ada362213ac2751abd04d609a8d3a8a83348469d453f826a34d229ecd211a69114622885531d99114614285511d750a1613b854f1d4909de13b854d1d2109de12f854b1d01097e12185491cd5090e12184511ca9090e121825f04ee0a147024243848638fa12fc45304be151c6e34453887615146d8443b8856150c6cd442b84fa15046c2427d84fa14fc6b7427d84ea14f46b0427584da09f46a5426d826a09d469b413584da04d46914429963204940a1843b162510863b181a908a50dae58c86f310a218ac40a43098de226ec0eb86c30d4a0c22186c9190b9607543c485ed06190ade0eb89c10f2e0daa150c2b705410816102855c845b081465a822d08563322136c20504da108465b435586aa10a22aac555085115661aa85588b3b15542ac45959e4e3cda2c9cf251e6d16467938f348b1f3c9479a458b9e123c622bfcf091e2d15ee76b828a8af33ac476345779d5e3b1a2baceb11d8915ce7578ec48ae33a1c74e456f9cbe39d22b6ce611ced15ae1408e48842736ec10945699b7a084a2b3cd911b4915966c78da48ac736446d345619ace35e2005c00b1aad157e0058d548abb32d413642058aba0814648455d991a328a134cf8704d10a0e7c2826884f73e1c7c542659f0a3e2a10ac2151a7d097610a8d3c801708540058d408437097469242158aba0994141827b04360854676455d84ba34a22adc25d1a4d09a67c4826885ff3dec17f44299ed610a22accf69085111967b384648aaf3d9423243559e860d522aacf4106a910de79f843688633cf421b44159e761052145cee505150a26771828883bb3b840ee84311dd907760ee8ef88aa73adc2a8cea10a9f3a342a6ce7d0a97399c2a4ce5108a3090c71d42819c160a0213fce0904fd09e670382788867380c13b4243850a11442198e010486384a219c4331c4111467158e2c8427373c109426f9b9609ba131cdc904c510d66e2825e850b151c14284351b8611446eb4435886a37922a3cdad0a8b365c2a1cd810a8335ac29fcd5d0a7b351c13ecd3304eb04d468f426d998e08b209ac42b026a09f413a8ce5198a09b209ac1351a2110ae6598421991a3282103cc21040d0a3660f820684d30a3413484211f2909a61348f9c851b0a3421584211f2510ae1348f9a86ab0d547ab842b1e990d561aa8f60886f10dc7aa842b1e9510de1aa8f5e882b10547a9842b1e9110561aa8f5c85170a2c2188ef08517077477e4289851210c4777428983ba3bea143c28708623baa143c1dd1ded0a0614082870486386a143c4331c510a067158e3484ff09fc14082431c310a062198e2684ff38ac719427984f209fc1218e1684ff10cc71242799c5638c213bc27704f2090c70a42798866388a13bce2b1c5d084e109827708a2377a13bc4351bd909be145826f08a23772137c4351bd5098e144826308a2376a131c4351bd1097e143825f08a2376212fc4351bcd097612e8281043633a413c425d826a3452116c22d04fe09dc1378ce6845b04d4689420784c61054103825f045a097421b41019e9e10e47a840e183ae04e408080e0810b075404580848a772c64428843c88170004205440796322b8421e43d183aa184420343c7847203b41e883ca874707541e34397962e03ec1d14395941e28441cb83948a73075418642cb83aa0b2a129c2531625092e002824a8a6b330c33f8cc0889318d43c182468013136c00484490a9905963268ba30ca5058e589816316a6059217ac2f5163102de0ec80b68a5f1d4c58a45258f9e2c5a28fc7cd162d14763e48b168a271d4458a45078e3a2c4a282c00110f513e60ef8a5483c7078c56941e583ca1522278c81b163113be40b8b18859b000416644ed91da2c6a275c8eb163513a60ea8084805f07440174185830a) (q (ReplayFast.packedGroup 6 0x7fa028c05100ba07fa3ffc64f173219423c5c78d0f1607223fecaa909810d2e731834b1cc90d1e7328e63068e2c721a5c34b163915762ae8286865722d419547f9963212445d684b28c73179c31c47f7962e35f422a87f59b0e3672397cb130b121cba1ccc23907311fce1b1850f0a051fc635489dc85ef0bdc58b47ef922224540e447ed922a17bc258463596322b840e482fd0c6a1242227cda3089e35f46c343a986b614ac1d447e5936e1f8e1568a08841b2c741068b7f00611f7e17583590b6d1f7655c83da8db71b6c34e81ce8fb726142c4864c85930b2458c47d58eb63c4a108c4df04211f464168a2d09811f3e05183dc8f9b0b743e247cb963218dc3d847c981ea276a1eec3df16fe0f723e3c88f16351f161db8b4507611ad644b86b482972c642fc814a8f6302a405287b116311f0e427844a8f83088c17887bf94162edc50247bb963a2c5402a84df006200d418247b9953e26dc3d447b590561754325479b8f362c623d8c8290bf213ba3d7c785154a2a423d4c9df176627923d3c78f15762a423d2ca2716511e8e44b85048f432a84548479f937e06ba3cec0e705330a440fd41af916617720d5c1ab035e07ba04dc29903f50236046809b164d1c2e0e485ab0e1516a62d4897f075d0b562c482d48f3721342d24793936e2ae4548477d885e0d9c20d477795762a120d8c6ef06ae108a0d4cd431a8a06a40d881cc87e319dc1f8477583f601ac0ff405980b22c723b9c6190c9d0bee55d82fa8dbf32c4062450d8a1a1b7a3b7c88304e11db63b683ac8e97025c3a5851b0edb2e0c1d7476b8a1e0eba164c62f05911c662d585dc8e2f2c643118ae1090d1a1630a849a84370a346988b15162634740ca821b1a723532080c1010d09155608085548af71c5c2bd42878e321c5c1434415820210520eec71703b9156e146855a88671a6421942798d3209e221dc28d040e10ec6da427f8d3209fa2b5c6990ad50976146825c8ed30a3410d4135840e0a3409a4215851a085213bc2070d320a3413b8ea284870a3434c82070485151e14682070a8d10ae146820708550a161038699051a0a1212fc207051a1a6412f8e7e8a7f081c146853e88a70a3410384528ec3081c146843b1b5d09d6146820704e909b6146820704d903161468207018909f6146820704fa36222b0c00b0ac11676080859c86ab04041aa45598202156221bc101086d10c608084308b171c642c5457f8e3215fa144c71705110a2e38b8ed905151d7638c8f048eb71c647834759932a130221fc43f16311d5e08a8da08eab02d42cc83f28ea7243448781c88ea32aec371ca9f0dc5141e589850717660fda3a7c4df0282128a3a6cd9304aa36523a5c0970a360eb23a4c78f157a2a1220fc42f083d1d1e58b8abb0d8e14923a1c42f060d1d06661867f19811cee6448619191508b6745835104591ce607a86ad04051cde58c878f16320b0c4278bbd10291cce4db82ad13c51cc644581ce8e5f20ec26246cf9e521b3c795472d840e0a3413682e104ea11dc698472b894a2e3c25346b18a361ac2394cb19092e12cc31582fc8e4f393c73987259cae1c8e71b8e408e3f39bc71b854c8a3b14745e0844a8e3b11141ab83d88e2b0c6c25c455f838a039c101400b851a157c38e8d2f0e361c54005471d84ba002a38dc1951a351c6677f89bd1e010a3667080f519c5081e58d82070b1a0a3234cc69916351c5e76e86ef1db51c5610d82148c5b18b42cd83708e2711dc68e405380a600b401746cf944a288c0e745b9831a16e2306c6cf0c1a0732388c87d112614120a3c14714111c3621784248e17220c4ee470985e211141f147078cf2161c338870597421932381c67b0cfa2ca2380c6770bce19ca37fc6770bce19ba257c4d9095d1bf658d84eb09da163451981608a7317ac29c46f9962628c435682da8def0b64176414986ca052426142ed85da0b32377c9971635051e0a38a008dd3111422046e3936e2a2234ac69509d91b861a181cc8dbf14a4281425396261d5c3538253173a141a358c0970d611b7678f8f2c8347350c0d18d448db7364c3f38d948db311dc698853c8daf144415f422d9d2608167538ebc818b0814062822c8dab390472b46d39a861da46a246d19e52289479546cf81260fb418341959a8606546a246cd962607341d1803f09cd1b2e7878f1e8d931fac0e746bf912a073a35cc2650505032e58a82290d8e032a35bcd691ae11ad611183e282532c5458b86bb0a4a04a428946b381f2073a358c0f303f51abe28685028d3b364c3f58d94822f147c08b844a8d37350c3b18d448d3337f44478dfe856b2af42f882b5022e147a065c0cb0a251a5e05183d88d2b2e742754693962e1f5c3094691899e0722347c3f516251a367558ec08d17135c256412380ae048a344c42f08351a1e08f81cc8d0b167421882ff0aae099418f82828d071f640e746819ae2361a2bec5cb096104864ee812113c907d62be81f4825f2c5c35d87d70a49046609781190a4919d63398ba70cd9035e26180d709d919c62c386790ca119ae25d84a48cc719dc2f4866e84e712ec13946619636162451884c28cb726442c485d51076192a32cc4df0945195e58b86c70be22b0c2254611905e1842320c0db01ae193231fc2ad0bc517662ec8b168c7b086410e82108c7717f41ec46398a56) (ReplayFast.packedGroup 6 0x1afe15686be8d8318141cd45858b0a19e40b244cf8d82133a477c3f102c91e4669787911629035606a864e91db0a5424d47918a7e23b2359c35508ca1e42094c129083a051c359844a91db0b84389859e8e3f393c7218e570e3d14e62e6853891d7222c46547658a6e14ac1ed47638ec61d940e748e991aa2c6a3aacd9304aa36522ccc3f10eaa1664435cba70ce5216e0ec81ce828b0514503479185fe0c7c35c473b8536102a396cf1b1e3e21aa2abc557063d0c8e1b786e882030c8c080459f8f221cec2cf420790b61cec3c882068ae31e4439d872c8a9f216c2a7443b8e761e4421d433990b615c2146c85b067104d639d813484ef216c39d8791051a09da121c73b0f22090a2a3c73b0f22151a215c73b0f2210aa142c85b0f221cec14682848a7f1cec29f44538e761e4422947618e761e443b042758e761e4413a426d8e7609b2062c73b01890b863c882e084fb1e4439d827c8ac31e442b0400b8f22002c6b38d7a85ff0c8c17f431f86460c7a473c85b1d0523963c88d6491c71e446b148e190b63a1246fc9910b1a192a453c6bd142a229a341c7d70d05097e3c8885b0e76393c12f48db822a35f246ccd9f1ad21512430c35b10c115262a4826290272a84409447d954611f444689e491af2a2c5ed886090ef11342464819921220622e2c0f310ed0c8e1918f75158a3dda191c323162d113e6c6844e833317140cc81ee91ab193c5cd865284ab095412881cc8f2335640de8d5a8eaf2c5c6bf8d8b0ead06f658c8791037a2c5a2d1ce630b463992357c52b0d5d234e14a849691a31f5479048cd855e0ec2465ca1313c91806099860091931534463c54b086523162a8855c9183284c3d448bf87c22d2c1f1413f827e055c3df415b828a056c3df48bd90e2129a454c623115103ae07580e091772c7426f84b8917326143778422916f1cec658874104d91b7e39d86de916335cc6c38872915f1d7472d48ad81e62112455c0a107b11abe22e836f0d5d1e0e3c08783039122a641784968c5b22d431648a7940e2f4450448a581ea03cc4ee4657827205041524621826604ac15244eb962e216432b4047808e13aa303c6210c0d228e58c8785090d22861318d9d1b65227644e8a84913f08b43124263851a098a103c28d040d10ce146843284df0a341374569851a15a2109c28d0425090e146824284bf0a3412f489d978a2a3a381ca930e05226e30b898512f122665518a8e82033c6c1408f210b2a04041c58f3091232c64378853a86a722d41a9488f88ae221625d84a884570104024822a8097010402583d890ff26442c4864a90fb2a944828a8890f7137c1b447279cba1c9a159c909056521e657089131509208630a882b10411ade6d0844f08aa1ada43bc51b03f521d65518aa103f5215e2cd88568ee3350c3b88d4490e704546ce45098a120792438ca33163521be5008bd9140521b642c86c70fa521ae1c58f2c8d17398c73281e90dc114be3458b6306f1144e297851300b210e425c4869800a073a433cae105fa1e4a35fc6bf1415219657087a68f1308f411b8b268f0f1e1c3c481c890c7398c1dd8e6490c30dcc542485f90222e642fa428d9b820a546df4215851a085442e8d38842b08546a8485d9a8635146988b6b1a5d216e73d83731cf1215e30f86068d130d8c34442478c3a091a429c9db17b22772425caa3153e0eca039c1fb00e607f2424caa309e62a32422c097052207ec421cb6d03f121065898047052205a241fc43909ae28220fac8b503e91a2e233868a907b277c5e689e28327189c31581c8831f064c0c78b2680b717342584051839a0e6404a804d80a2016c02680b6896f2b0425b4505910207c428248398c2a2082419cb1b11061982408c5d30cee1942398ca9f055a1ccc3dc86a90e611d6e10086999692080a0d0c1db07e106660cc81a1055d18ee6c982511b290ede1da8b49076d159e42784908ac7159c2b18d931b2a362c6bf8b731af916fe55089dc8b1725fc484897882071934081864a834f27740d389e0801f003c00a825b05d611141ec457f9cc6399447e8b1a88a32c541f583e70b6216fa145c52b0c750a1e145828684f30a2c2bf426384c609e212ec25d1aa10a3610a8d52850f1d6c2c542818eb63c520eec1dd1d723b42103c2870d32081c146845084ff09fc34c82811c95202613f8e468ebb09fc72241dd83ba1d72144ced505110a5614a884316250ca658e8a09140a2904111832888db02cc4044013802611b238cc0ad0e311f7e0e284610fbd1bde1b086f68f5f24243d746e793222042342cb1910a21a12316c6e70c5916e62dc8b128eab02cc3aa407980f201dc1c683e2856b0ad458b45b38b662c622e7c7830b9e16b22ddc5bb163120b654f89b7150d0bbe22d82ef0b6d1e7e48d879e9047117c1ac82d9081518263048b188a83156c2a0481f86ae111417883e0859717bc165481d86ae1c2228ec51d162d206e55c8a8e90332a945454817957a2a2a40ac46908d60712409c785150d1ebe57087ae902317544468aad125d20364828ab90dc50bb623482ec90173b4c144402f80ae00ba236c46d05d9202615686ab13bd201e44686608af715ec2bf4803868e0d2c593459f84da09d417081951a5d016602c859f16290136026804f03fd200675e86258eba3b3c0ee405d8c4a2c5a02dc05b00be)))) (q (q (ReplayFast.packedGroup 6 0x51c08c81ce84d309ec13442298a560a6c281412f962e21343bc812e82532514156405b80b6137c58e405b9626016c23e8b1b163204a40dd845d171e26f458a836f153e2c7426984db12660cdc222861908460bdc4c8888d089211b437388e909060fc433e88cb0452056a17bc50f084d08a6516831682532e3c4de8b1508722c5c3638697158621bc44b8b19109a0bdc3018229019604a42cd878a8d2f2c5c5c78b150872216458c8b1d088a2c5c4de8a9f0f1e2aec34b8a908d7706ec3f945cf8a922544131447d8d3e016c23e836f0dd22c7223ecb17162a2c6c21c847d0d8e2a7c4db8abb14122c6442687a7081e1e3c56b8add0e8e0e5407c87e50b0e032c407899c893f02cc2cc447d89ae2c72144cebd0511016e02d84df163911265138a0f13c90e7647f828880b72c7435d8b151626016c24f8b1906122c6c1b1839d162a18bc184897f134a173c1958ae112f10e7629584450e1a02fc05d83c50e761e1409581d3094a140c4db8ae10f5e0e7423e836b07ba27c4051844901f91aee58e8b1300b60a4424f836f012e1114287869f0e1a11c405f80608d23202472d458d807e058a284cebf051112de4aa8862825f2c5c35d87d7025d12861e2873a893f2c5c4328b1887730c745948a2713c10e7e3018690835f2b7c4d384b6828b191c38b405b80b62c544c440fd8bbe06bc0e4405b96362c644d589ad0376188c58a897f111a10e45898b1d09a6136c34f89bd08ba128424f805b137a188c58a88a710a226942cc8ab90cc61afa02dc36f0a56111454f850f084e1424428805b0c4625fc4468b130ba620442fa8677125e163414a8827106a03f44a9895702c219bc45289a70f49016e1dc8099073e023c4978671117e0f741e282ad0446028c0e8883d0f821e7c0a28a7300b50ee649883b907ce1e220a2c2ad0d860512213c42d074e109c4b049ad89ae2c724d5cb1910ca2c5a4d1c2ad0bbe2822432ca9f10c926763fd8164928b174c4a2892e933723b40fd469f8a1e0d6c18041458d3e05140e749998776131a4cbce4311c238da4c9c1c90bbe1a944ee4697962a2c5c36384f709fa2aec53e886f0896088c34b498b807a0f12080c86711fe04023dbc7790d061eda1c2c38507260f7a141c6c7028d0996132828293132c643c2882b0e2d0dde58c8779109a126a19ac52b06ed04be19a8ba9025d16064c885810f69261e415868492fb031429e494b9ce2215a4a1c50f012e07fa2d0c8c708690c0e7888f1f1e6610c41aa827b04d2232420a8f2d1e5e0c0c78585a0916338dc4704865936e21922d1cd2f162a3474589894111c2168c1a188b091cb35a46b885431295238e7568ec0835b350c0d68d4491c310d44738e4f0a9922c646c842b118d1d8e6b4842b118e236c3b044218842350a2b5cf29142e3caa2b4cd430ec6351219bc445066d141645980af0a0906c64c281b084ff15a413f42ff8ad215aa109c2130ad509ee17f827a84cb0bfc132433991c20ce2433c8e11d31215e4708e9684bb09744724215842a2392137cdb904dd1fde6a788e28a6f2b1429b8b168f1b244c43345678ace2c6221ec43d163111f6519847c8d5f06ec35747198de6215a236c0b908d91bde1f6853306ae111404f82f107c91ae60548718895f115c09284bb095d0a7e14a829e8c0f250c58c445b916a181a1acc45b0ded0bbe1ac82ee8bdf1ae43fb454b91621fda219c54b08650bde58b878d0bde213417b497b8a1e21124bbc6c50f872c5c2f887c292e70e5415685d311a91ff64c987fc8ec31d842194967812a02da4b2c835104e0c724b0c7891261257e6ce85488d731ae44584599816a166221dc0050731098e21d826290d70f1c287805087e70fc443583f292bb0b842a1495b8a8a2364170454b8a8e04542a546b388621054359431f88620c7a28ecb17158617c442c86c70a390816102828889c3059c59d84e08437086c47148e79cde239a4a1c615109e250a4acc84d0ff11ae64a88d9c8d272c54698819504bd119678784311e3e0d5479682ff0d710c7e1aa841505fe119413d831f04d1159e0c9856680b7016c0e445d98bb21a4c0e7495583b61a2a4a8c4551afd192e325843289cf139c0b480f513b921ce4398b16887b213c21e494f85023c82325c9270a95035606a864a929b2c546988195085523a62ea867b106e23a24a5c7f7022a36724a4c251023d0e0658b82a70701251e6db826e92871de441584f0915735344714421884235121bbc3771155004e14d80130389250673688e6849f093c156493d8a7a0b8249dc1c70396071249bc04f00be0f72499c36f0dd124c60fe8b5303fd24b61708d7287f301741fc8398924f0b842a2492586ae248e15783fe9243398c732857f11f22ca235cc6b9082a2326232831e8a9f23242a7491f9c86395a48ace6d11ce3a4a105c20904160f621a1ce630686399238fc71f11cd08be11c822e9217174c4ac892e8db71d5400286da91b3350c6a281a903b21d8a3fbcd730fed04a60948b148fef35f43fb8d8711b10ffe1f183df05ce0ffa483cdb304c515e664f8cb10e82151a080ceab0c4a15e42d3880b050e0402166c2eb05991426149850888a7114c21949038b0e0d92480cf29142e3caa47fce951d4e0d4475e473b8e7607122cbc8f70aa107d62cb81f48b9f17b42e748fb84be38da47bc54d0a9d) (ReplayFast.packedGroup 6 0xd143c44157963628c40b6897f111a09ac06c8175088a0dbc0ab847108e618cc3864175902205d20abcb1b146205b44bf888d04d603640d3802f06de0b340b681e3121218bc017836f059a137c44b8b1b146225fc446826b01b2213c32b8353092e07544b589a7133e20c441285df02ad078e58b808b0cad069e4088175911a102441687b9136e27c428282fc82e71a8c195416d86ae1ba20aac831108504c63698771039d04162fc87fe82031aa450a840081d725044cb834303d21d5446340d986ae036206ec0371a61026e14a809a81b305545e58ae1034e036430a8c9f0dbe156c10a800b1e723b243a080dd12a221ec22f8457028204946d489551a3632c442786d90ae235fc6bb854b0ac61d5c137890704fe20244aa884f1afe2c5c3a08c9f0ae2099c01b8d311b523d8c58d8e370cb616247208d690e4e397408a83ef0a8a15b44638339086a203474f81011a86068c369816d020a03aa06ec615105e26f406e4105887608ca06ecb1b111a037206cc1a70c2a20bc5e58add15ae00bc26f889702ea1d3c251849b024a2c6c43f85891322174c18783f702ca04c406c8105039e221c0a685f3098e23c44798b29152a0c5c0f18267109e2c5c11f82cd041a0fbc0b941a795c21ba20aacae102a905de58d8991100e2c6a0bac8710959055653b8a63088a0dbc3748337084618c4377882f0b0a217c0ba845d02aa28c458d4175905e16145318a771796137c44b84ad093621c44278b170d5e05520b8cb170f161f0a0abcb1b111a130c27685fb0e1e05c40d38b2882ab0ab44f188eb02a903ae41788ee80a71e1457082b2805f014c23a8053137a1f1c0bb8053137a1f1c0178a9f0f5203ac0ab89090812203c4f887970f3205d20bbc82f0c2a03720bacb1b12fe28c413580fc82af0e1c37440eb80a611d402989bd0f8e03ac57083870dd103ae417861501b90386298887681bb2c6c0ab858902c9020e33683ab049d01361cc804d0399014e26f8897005e03742b38839131e1e140de844509be2c6c07080830ace00bc4c7878501d606f406e8839088a137c045805300aa015c0e282d3073210940bb405381d6137c47484b900ee18cc43781c50952014c23f847904b5020e417861512ae26442c4816510be2214343805501061624438847f08f20c3c2ff8978810712a40ba823301060e62343cb1b0b1226443e3820d125e17ca2ffc43b07e117ce58d830f1331109623f84790711096e1cc838882ef12a40bb817382ea08ca070cb1b005e263c3cb81bd01ba159c41c87c70f722a7c3ee89b71462285c16780f501c22c6c3e3890d0ea6064c2c18811105e25da070c3db0eca2ad412d80e1088a137c0458173097201dc32b425b905e18544c887590bfd05ce222805500ae096c0e285f307f2109403b8b5b041605cc04f8686931f137c44b898e935724844a040eb836e03aa4cec1c507de03aa4c7c0dd105e12ca41cc3fd138e27140c987368acf137c44b802f162e1e3c06e83fd138e27142b34139905e20e206ec7c709be2b8444b874f094612b42228125027221c412d86e908f6108c31886ef105e0bd458d82670b120c3c1fb84c7020603741dd81cf041a0cc4002884f00aa05d403b8b1707320fbc11948178f1e205a4bcc38903fa026443f497782ae05924b0c86f038a015c15c419b833607324abc26712a9234e13388d29087263c4ab47f18c5e2694195858a8137210c04d47dd920a1f720abcb1b0b12264454f8a310f521fc4263815707e1255e56b8a9b098109ae58d88b504d501b603681f892ab20bc30a82f4910b0494442495387ea0da24a8c3f510f524be43884ac90df0504437469590e212a214fc695163501ce039829f03f51ffe35184c48cc33ce421845ff8bfe0e542e987fe810b072c042409196360cac330404d812201321a9c60906a625e2127ca0f1422093a291c52310ed19a602c86688f0720a43c184ee8feb35c43fa89068db3150445586d90fed109601084248483213c120408380fa020c19848e980fa020c199419d8472067244bc3f50945195e26f874f10de128a2f9c3970736109604383fe805f00bc21285f30f8e117432b87b88be700bc2128623105e137c25184ad07ea0bd44388623105e17cc2c288970e61195e311882f0be616141564425805e20bc3e3842508ba13f430a87b90b0a0ab442f86ef088a108a212c02f105e137c25183f50cae185417a84ad10e216142128897909e1abc58b486f82720712212c4450e62108c377885e805f00bc58d419d81e20e22017c811126600bc4328b16819f1114212402f83761abc51880970d3e26f403d84fd08e613d4167863301ea1ab40fd8445011610941e280cf028200ba0cbc197033a073240cc785105212ca408c90906e61ba2407ca8b17ba2a1a259c4ef175e12ca3ebc82b0c4613ba3dbc9b707f91ebe6ce826e8f4b03b40e6473b8fce21a412a4717962e2b0c4bb46cd8492047a355c0b30d561eda35fc5870cf219322c0c61f0b01175e2eb8b168a3f17c428f469795c220622ccc019002e006c366447d9ce20ce222acc9f196215e43a08243918e11543b1410184be090c4738100884f1d8c2a38455118d108622e866a8233112c08c852481972c5c55d8b150d8e0be43a380cb023303e408c42f78d3a0a6e3a6842084f71a2c0ec8862828f16640e741199412)) (q (ReplayFast.packedGroup 6 0x196c41d85d51756055237cc9b710250dc658985890df10626052832b06e1061e58a81871682062242dc6d310b6066a320c9e50f5221c43208b12894b21c4252488b8fde17ba443c775119922161ad8a868277243409d45bf946216fa26ac4d509ba2c9a3e5c7cb039d220631283511d7921fe1ab870c8be706f43c285f286e31bb41b84877813e259a432c109020e112a42fcb130bf21312260c991155228b441a84c087c30a5417a42c7917e0f8458b80a3109e0b1a3bdc89105891ac62e588d4891b2c6c3bd84ec888f111c246402382c6008c01945f385221ac21ffc52b07fd03be58980ef031a0ff22cfc6df0be507f628d81fc8ae315c42cf8b128d3b045434e8b1690331624417865489fb2c7423984710c6613f4222870c8c3707242cd861a84bb09746a182150ed2347468d8b691a89133658d8a3309990fe61fc8b168eef1ddc58d417582ea2c5220dc41b02ad1bf64b08b148a530a7c37e450d8376143213ec4670a5109d613a827c8bcb09d42f244a989522c62075c0eb16391aae06086aa830706e40c144b5897612d20f4c1e916290db6417836c8bdf26e42f747eb90322c621c3c615070d1f5e4aa8b1888171f5c58c431f930e2c620d7c855035d0c0e181831e808b0114589437586ea102a39dc7eb0e7512ce2598b189087006c00b819a9073008400e819a904b2c643c2882b096515f648e857c90372a8c55080970f3904e657082c50271205e1f483b700fa0f82408c5310a42063a3c3c2af117d060e05081828cbb1e1c2be85cb0cba2352015c331005612e22e3c03d009224c2174cabb05d106a62e381a8895b128c5b184ac82bf057c5894807936e2a8431f4791936e206a381ca990e0517ce3c885f28fff01ec31946b792760fbc35b47fd817e0f12160cb1d05822d0419847e9963a049426f84a28f072c642fc8782809b025c1d783b30eea021c02647dd81ea1a941004051878e0142139c45d04e51f4e04781b903f51ca613387288d7708e40c6811e8a5314a435d47cb8d521cca1fdc59b0c560fea3dcc12516251e8e3c28aa115191a8658986a10e5d07f604a81fc8f431c1c0e7477b973612f23bbc1cf0776240a327c1bb0f1208020bac033030e01540ba43b58f8e0ed2326c82b0c9a193c2c385d105591d8604a874987da0eca396c1bd0f1e1e141e58b1684e3146c138472796322b843c287cb0f051c3e57089130dc3205c5ed87488db31e145508a888d6f0eac58b4695844612e2343cb1d088a0962329c095126119261a88ec08c830494253460b9546143c54643bf963a0c6c1df8b41058117fe43884a482cb0594329864d01321bbc1d745fb8dea2c622f9cd2f162a2c4c68d8477127917be44187a28bcb09f448342d58132025c16a45d39d7e18922e7c7850f410cfe19f87888b1b16340e645bf8d5a16fa022c125008910ee438843a8b9b05fc2df86a50589152e58a854b055d16e607a86ad02cd1616092860b1629159e26f88848a772a8429d454b81f6114229dc9130f25141e58c86030a75141658a812509be07a227cc28f04010e261488399009a03b41c4431f9e363c4478f872d1e660c7a205c4710815133e3bd84ce89d335c43ab8d8d0d6d138614a81bd09dd130e02c825888d7186420c4045897616e2020c041008a106213ec6df0ab634e44558d7304fa17bc0ab446988d611a431944b590e20b3c58d44a98c062562129cb130dca094a23fc991128910ee5898191007e139a212cae1084a10ec58e4479824a135422fc4b5094d10ee1ab86e8884b185454f842515ba2b5c58e8991111a2c4c58a812509be128c25389bd146627944b986410b0e131a212cb13162a049443d8b1c81ef03dc2eb441b8856173a200cd7f0ec10ff62708b1287b711844ce41a98bca12c20d1c08f09d1066e6a18d4503522c4c23b8b150346066a1d5c78f0eed0db6589829501e60582185c78f15090b86319842f06ae106a131cab910f107a60c880550065060655d85e70fa505ae6b48b171afe045413b41578dbe156c69c88ab0a7a0b844728d690856098c46d854882ab26442c4864882772a7c1b6413985fa172206cc8c309f100be58d813902aa036409d89bd005e20bc30a858902ca21fc2c285d3132224ac1ed8a59111a28c40f482ad13ce131c1c186a911e6073a0aac0d9027618540ab823509be2e34253413b96360eac3cc8445005e055c30a882f0b0a137c43f85891322174c0b283fd17ba22140c083f50bf21a544408155098e130c1c1816b027623cc47e81cf06620bc4185418181b220bc2c481651322223451881e90a0e0e0c0c084c687fb04e406c8615005e20bc43f892b07b50fde195889a87572c6c09c80d90c2a00bc417887f0b9a20b4486814a84d7173443f402f81b204e401789bd07fa2c5c0ab808b08be21bc5c684df094d00be09c80d910722c5c017826b0116195a1c3c8510c210a66079829886db16ac543434d869a1b8209cc15702721e3c3578b168273055c06c89510272213c3578b1680ff00c403f84b886a7188c11a4345911623021a1c84f0f1e04e2169c1bd02950b3617e8a868567028c334426b86da0b3212dc90910c9093e146857283d328bc3fe41e38fd2073a0d3c6a31376277200ac011002a11cc32b4157963628c4446815713221624263882f0c2a040c320873082eb03ec0e6416d8732) (q (ReplayFast.packedGroup 6 0x1e9a2c1c60916250dee417837a86932c4c5188582867f2694334416d82da0d241cc416d867e05b22d4c6990ead0dc641d83708b07160c2d448579afa249a225cb17109a112a1b2cb1b0b1226141b24809963218bc16147f9963218543c784908fe32c5c6bf81151b0e1eba062c0c511561fdc42e897c8fa302ec1e246598a0634e43fb84631a3a25f223bc55b125a347423b86591a3504d628181348f7739cc42b47b99ce6219a19cce73067115b6404856c8f63202472e475d8eba15b23c0c75d1cb909be6cf826e8dbf367c483425d84ba35da005c25d0015085610a8d748d3308546bb4571842a002a2a1c5710a8515162b885448ab715c46b945418dbe15022a3c6df0ab50316062854084eb09d42a3461b95c21fc2250c78109410a4e149883c8327064c30d441b84ea106a2dac5b51631187e3dd8b188423084458a435f92260d7a286c6a50d310af615e8b1a875f2a7c1d7418995561f4209dc0ad0275029e053818888b311642864539921e14e21f0c63107c117be45989110bdd16d630f87b08b532c4c41488da8a0703142ad44c9962e35fc08a805e896b17c4561886c87ff132458943fd805e1ee219bc48f00960962086c9b711290056086875316321fe453f8a8314f624245e98373002a2c720c7c18f07f900560e88615066e16a41b58b15024a1a5c26f80151636129c25188bd0b0212d427a84f711d61fbc07a82950a05043658c86150ff229fc5418a7b12120ffc58b884f163a0cdc4d087bb02190ffe58c83ff109e1fe453f8a8314f62424487890d163a0cdc4d084a9021b043458a84b5024a23321ffcb190c2a1fe453f8a8314f624141b987bb0d5e06ec58e8b1507fe049426f85b5163622f408682ce8f771bc421f43ff8c0a14ac58e8445128604943dd839b07fe0b9c49e42438856090a3fcc90916260dcc58e844508d629ec487890d1506052a3e6ca6914c61fe2361c6e50dea19ac58942b78d860ada200c0970a1e071c3ce4243848610022d4c36f0dd10a7e1f487cc808f0a7c02344bd963612f41b287c70b510536010814c9267099c304465d8cba072248ccb190c060c7a485c88d163523be4828abd0679107e222841e91cf18c417a422d9d3e08b2255c4bb024a12aa43bcaa1136e201c0e78bcd08d920862cd88510ce91cde58c86150e6d040e2c4810283e307c44c0890a8e9f0fd42534659832a2c522e0c23b07da21da2a6c8b9062914064738e4f0a99139615884e489431bc4410430f89c6095a00acb1909fe137c2568b130d1e128c2e088710e9e005428081bd088a24cc19b861508462c6c02486ef046a20bc2c487df09420c5453b8a63061e1f1c46583f0885310a432c47a992321b823cacb19006e1c160178b148a731e5429c44cb95721b62264c4c909950a4e35187a9110607220f2c519052610b40f24697824a21ea230c4610cd5014e0298bdd0d2d0f2604b83c88ca31c1432848378cf620dc4774101946204024d3cb1301520294518858310bd268631884908fcf1f9c11f8b16933b15b471b875c829b006c173814c88bf134c22f4999962e08cc1cc834186820cfa17dc2c505f5095e58e844504ad147e55e851e8e3322d438c45ad8f3216b21afc35f07d222fa4a4cb1905fa141a25ccb1d05d612e2231cb151a5e11dc2334211824a0842035cb1301da01ac100412d963602c42c3812d098e0334231489985fa0e1a0adc70702b5167e2cf85448a4714ac44c44e589ca148a4a1cb17013e013c118489986b6248a125c24b162901f603e81cc90e726f429b84f7067920d6413883516511fbe4c8888d0bea1afc09081ce8fbb063407689488adb15b47278e5a8a7b1b7c29e46ab9056175455686aa8f7f1c5c3f741e79112284c4ab41e190e6241a0b0c1e103ce05821f1c3950c9901f603e808707c5119e69c88aa862726f423387be84c7025c0ff89431131042e4db826281f303e4085831286330fc418c41338266223a3afc1b30ebe2c4a02fcd8b1b41013e027805f07bd096640a802704b11a6607a86990fb9235e1b9835b11ad0d0e2fc834290b71dc442d4997878a1a7a3c3c3570f0d24f658e8b150a0a24f40e6498f9ad20454229498b8baa19524c3c83515ae1d624aacd31162a2c4c68e895492ff0fc42e849798f1e2a321d7caa3012e0eba4bbc9bd0212124c50247c981ea1f245ed89e0912b14dc2958a8c849703ec0c6818682b7201c33b85d0827f22540ad813f0495062e02a8191031501ae035806f02cd174641585d0891b222424648f191e22c4a4b9c4d70945045e58b884f0be2045a4b3c8a71629222e0e4832b1115054e68d81531a3905c6561817092c31e5c13149598cfa2684337495793ca2ed44f04549937a098a2a3c547022a15224aac19502ad19e633c858702c924f604482c0924b1114492492b8b120b92424c53710910af64c882bc8ba3174446a4903962617e447eca310d5a1cba0ccc19902e91f0e58b878f0f8523ce22281b08d432c4c37586a091e316242624613962e1f9c30948ef8baa1dca472c4390959140e0fd898b0a051a3e256868f09450d4e1a98b188e93142c306459581261d22181c5950605236e356885e8e4f246c48e8b190bf21c9a466c4df094d13265de84c8880b24244164047808e13b4438815e829b0d6c15783e4825b04b4263814d0809230e2228b1c82ab) (ReplayFast.packedGroup 6 0x3bc26f84ab03d20734491829f089a110c2888517031d014e3c2805309fa1fa20b1cb13097604941ad850b053e10bc2bc85bd1676058a234c35712e61114234870c8b2b165406183570dd22c722cacb1715c2181a212c7fb0c0610922c5c0570c7915f636b88c68af32c4c09285990e91033656c80cc8adb28c437586ed0e15057e18e895681872c6c061861502be2c72061cb1b0ada15e458e882b12a2030a2bcc12510f62c72125c357088a141412589228adb2c4c092887b1639057e41582b909be23cc0af44358da61dc421a42318c2a02e4118453b9d3e14ea027c09f009e01722b3c5370f9d14ee2d3835d1d55132e74f83510ae50d761ae87b88957027c1f683dc831b10bc1ab883b0322063442485950955131e1b388848957006c0e6449d9b2a1f9c6c944418042007c34540b1816202cc43140bd817a03044314019802e006434543c1878211021dac42f012e1d0c1da4485936e132a1dac097076a16fa240c4d908ae12aa236cabb03ad0da625188bd06d226f40f3443590d2066a20ace37116210d43dc440b91fe18920c4ce8b06a22312066c9830311032606680c9098d0fa657087ea86cb24cc589418f890a063a1a9c93d0fa2033a197c07f07450c3e1878b1c86332ae443e430787fa21ea116c9b705c6132a0adc4450675001630a8b1d06ae1e1458d80051056176c26f88f3045a22f40ad86e9065d0c16408883a85a310bc31980ce81ef2c5c3bc87d901ee174215dc95d08c10ae60a181250185091e2808e92846302f44bf422d8c2a176c43d42118f0a2b8429d41f7925a1fc2002c785000907ce4a087b883db20ac56b8a9d0eb107ae34887ba837f39040f5414b95c20d4a063c92d12b900160028baf018e052c58d812506ae2c7426f86e911e6057e45e815a8297052c402882b01862c6a0a5c74504ce213c58b80590b0a0ae478d80c707163c2c0028ec91a62057c0ca8741196221544238baf0cbe052c68e8d7f037e327c13a85031a720fa42d4897d125a361c2bc826f001609742b1827f0ada07b4745828d06a236a42198e4303d615d42bd858f16362a84745838b1e7222c47498ead0c92202c3ea8f211e6210c41aa8269119210547968f1f1e1e18941168ab90f262c7449c8211085223cc326897683db20ac2ea88d5163506fe00281be83d71ec424e41bf86ae1ba458e414b82960d5c3748b1c82972c6c18a86b1132a263418e8a310d5a16d40a585df037d057e063865f02be2c6c58986ad175e211c42a882b1462269c18a86b1132a26343c185df063a06fe44189e082bf00141ab86e91639031e063812510f62c72063cb1b0cbe2c4c0af8005109e2c5c3a2826700b2031c58e415f862a23cc58e40c789be208c20f84810c65001606380050c4619942be8b1b1166240a063c0051636261432f8b130c4620642e588331205030e58986ad0fed0016311800513022c6c06188b511662c7402980c7155a223432f86651222091c467899281872b840028b1b0c46199c2c5400586ae188c00286ef01862d7c2178b1b163a137c43d88bd02b5031e22e8566818701641338745018e2c72023ca3106c9001657080590e8a00140618b1b02be07ac0f685b115462614311880f058a246c48e89c7151a06fc023851b03d5011e0c486a5076e20f43e383950c9a264c46e88cf03e607dc02341ed84ce031c58e41eb9636188c41581eb0b620ecc04c865f012e23520f5c74504ce01640638b1c83af26dc3d1415f8a1e20ac3118b1b02be16c41d980990cbe025c46a415f8e8a099c02c80c71639049e4648f390829031e0928304800b0aec4158b1b0caa261420580c70c46099c09381910b620edc18383b30f8e2a8c0f981eb03da07dc37c89b7000a26dc55d878f0c15001639382c50b9a21242368b170d8208c40eb8a33000a0b44050815f038a00e418c41278816049c3a2826700b20c1458e4655930a188c04c865f0ca90aee58d882b0fea16c428782bb07651fd620581270e8a099c02c830516390aee04c809705750e6e05980b9018221da1cbc537072e0e6a3abc36f084514fe4db87570f6d14d632c8d2f162a32c464f87410a7e14d2325cb171afe045432547bb8e4a1eea3b5c1150fe9118608a88a0825735a446d4011812e1daa006c011001a04ac2304943855e0d5c1f240ef962612ec07746b190561ac249ec4df09591e067208780922320ac4c54749962612ec077874889db1f1c276480995c22022129cb131052094a487cb190f0a0c7a42ece4308690c0e1408f21060501c604c893080db01c403645fb8e8215120a1c1430bf62c521bdc37b163114d6658853510b923fe74f88fe90c7218c58d468b8d162c72483c35d0671161630a8235162a21441c385851625118e2a084631a39194e11d86528cb334bc32c46d790b6249a24ec7bb06bb393c72b424583de148412241a381420d740d14245848a127436b42bd963616243168b1b06560af40e443df8a560dbc1ef48f189c207e242ec92d0e26156a3fbcb13146223c21b6c82f162612ec1b645418a8222ac3fb885d0a7923ae44488c08333066458a48db92ba228436f88cd822a215a44accb10e8214fa1f4c8ab0e36031200dc44500360b9c3c3419987da0fa40cc4867924e1c6c2a2434f9546146c1a7873285830bac160483b83220634492460d86ae18323abca9f002a))))) (q (q (q (ReplayFast.packedGroup 6 0x44c2d0c9b7109e18543c78b1b088a15341f888eb14c618222a7c8d11e1e3cc4359851f9e360e2c36e450b9a362c4c71b8b1b11f623dc41c86d304f5007e00b801e8a1332c468d8b131ad2327c2a2854e89bb2b84316889888cb1544753841f0a121192262c6af163a2c5c2628621162513165898b15006d00ee498803b00b9007e58b801f0bee2d6c36043e1993e32c42da886685df2c5c08a8d7f1ad2327c65888b70a8a168413640cd89ba0332136cd69128222c422080bd0c0d08ae6b48b171afe04542854183993e09b20a0c51f162d00f626c8457162620bc25189530c4e131442780f5162e041c0a0851b05de14cc43783ef030600f411581fb04ce0f82136c74104d9142e28588c68c4f050c3eb46258a8e35a410a8d1b0a8213a43d7874103c910466b48c9f0a8235c46c38e3716362c7407589410a8a02f42084257963a138c02b825681bb151c2a0846701ba3472303c85b0c9509b66b48d1b0a8235c458981e504da181a310c87b02862c6442787d68c0f22843a68d6911b6228434e84348beb0a542fa404f962e12dc4018521009d13e611b84f887af2ae443c89610f32181a1eacb1d088a2c5c26f88bb041a0f5c1ea816d00b918766b488db01d6390422346119ad2250438f80190db6114a307c78f0879181e4d2891307ed08d611a887a8bf725044588441017a216c3b1454f9c6e2c6c7278b1d0ba6210c41c86d30ee21b6c13d854e8ba732c472784550b7111964688f310ba61192075ce4f0dbe1b5407543b18a3602541f683570761131e47b84c70af1174672788af0dbe168c72085d10a2d09de13b835103b917e63458803049213e22cacd6912ba16521afc2e706bd17863b188f681972c5c3c78b15162e213406545db842a0ef22e8ce5701d50db671b8e410ba10096012836c89232c64570878f109a0eac2d284910de20b122e8c8b10e82090a2dccc9f0b7109ae30e826a8823104425b44479d3e3a4c29d84468b9b066c2bc45cb88ae135c25645b79ad222c44a08441017a16da208c0b9082116e66b488f7088200643aa85b88b7f252c3dd844100321d544504597993e165a2cfcd2f162a347429e859e8af3327c65885788b731d0412f45b791b2192a2dacc9f11290c0e10383028b4f34745898d7d05362c5a2d1c9070e45167e49387130b25167622080bd12b5166608a8d6912be32c42c9459799621d042cf45958f5e233413744c195ae13020e1cd1d0dca070a22cc4590976188439545658c462b8430844a19d3e14ec1f484b08537159414d44479d4e1282218c265088e10c20fec23b03f90a6e697829b1629164e64f85fa8b2326dc1d545798e82097a254c78f0dc2245c3d484a88aef2c5c08a8d7f1ad2327c2fd88c68ae33c2c258429b88aa0a6c46345658d3a231a236cf11088e0e2c140846c8ac7200422645619002253c1c584b2889b3c3c2238559089a0e2c798455b8d3e0ab418942f785ee155c15d871303c915661c584428aaf118417b454386a212fa17bcd7d1b0e2c5c45082f711b5118e2a3846285bb0b743a545179c82132c29d84b089430a2413c84a08a23178406b40d38b2e077203ac0d300e9119e23385408a171d0443344c790721a2a25fc57511c612c2233c71b08cd04d6062871b026912ce2c9846c889b0ed422644259e1e10921fac3f5096510c67988430896315ec40584a18b1e2344236c3b51e621136132843188620d4a0eecebd03b90a061408590888f0a0479144438faa1642212c7d51e45107e7568ec287d33aac2bb43c18ac215921dec5710ac5002e0058562876b3d8c2ce43739ec615621a9cf630aad0d2604c84b08683168c58e408381062c62027c04f162d0b862fc8424819b14c4066410d821a2c6216cc4db01c10ac6052834882db0d040b641c391522c6200dc021003507060e181c111f21f8416f83ba853f2144250429d90122c620d1c1b9034507960eb8542827712fc0f240a9815204ea053c637014d08460a1860e83af15042ad4135826a22aa0e9c8b11d25030e0298b1d03a6030c238847306c60b4458e41d3890a08441b986e88187030c49e8b1c821b2b7442a84f081872c4c061802f1639030e58d8b1310521ab44d38a3100a6075c08681d300a6084406141d78d4208b20e9cb1b1626014c0e9842f16362c4c3568a3115420d8c42987c70021074e24289b704220dcc1e083b482c70c3448c410d821a2c5c0298b1d109e0014236816303ad043658b884f00a62b0c086842f163a00140eb848503a60dcc130842283af10bc1b18689084618c413041d38c62189c315877d0b561b620c7c9bd0945043658b896d00a60014086418d85da1bf20c0c62f109e18220b1c9a5021b18bc12040cd8562111a029c0531639030e217835708ba142c1d481d30eae0b842db82d9077a1f12029c0530186137c4db80cd06ae10bc37480cf07d22b8439380bf01761a3c1e28812819b18bc0664053963a014c06183570dd103be3418180819b18c420f40838c0610fa029c0ef16362c4c58e84df15421e144db8ae1018618bc02984c70b2a04340668125031a058c37c81d7123a246c4b48ab50a0e092c0198267054e0ac402c829d0bfa020c1ee883d07ce0fac1e185b882c7030c217812306a503be5508785136e2b840618b1300a6131c2ca810d02c61be448e891b0a0e2c7458984bb024a) (ReplayFast.packedGroup 6 0xe2c78d8e4f1cae03e474f801b09561a340cd82790b1e053c5708091017204b425b8a731282159468e845311ee0c0c6d4412d83b6285435e815081232c64570838b1e36046422e8f0b06a23a2c71b8c9f0a8e35a42ed821502261854238808f09ee2c6c4798135089e0bfc03e87f10eba0a346bf8d87022a165c4af81bf0aea03e474f868d04f2163c1b184ab0036066c7278b1510a234bc658844502761d0479c8157015e02b4441879f027a1ad4449809107ee088c1f383eb07e2347438e8335025a028c300828f0ce6117c593805909b61c520abcb1916362c5438c8ae107163c6c08c845d1e160d447458e37193e151c6b485db042a044c30a808f09ee04d422782ff00fa1fc43ae828d1afe361c08a859712be06fc2ba80f91d3e1a3413c858f06c612ac00d819b1c9e21446978cb10e823ce417e84dd07a63474096414f8e820e2c78d8d69193e3b246d4803701d6347412f40f99c9e0d447458e370a8e35a42ed8215163204640478b1b026a113c17f807d0fe21d741468d7f1b0e04542cb895f037e15d46978b151962111422e8f0b137a3ce41c58f1b157204fc07c861510a2127c09f8285134a073c2ad8177127e1a5402c82f281f33b242bd8da9006e163c46380eb1a3a3a4c471880b11a23cc4359851f1e1e20042a984c70b7207642b4407d8226046404784f7027603e40a7812509be11e40b88e4f1c6e327c2a38d69042a044c58c86150232023c27b8b1b11e604d4227814f1b52251c45780f91d3e0d4474585db05fe1d74146857309be049445e847909ca143c1b1844500fa1e3c4278cb108ba3c2c09d87411e720e2c78d80371a3a07942df868d04f2163c0ab84070f9a23b4764832d078e193c07a818501721cca0c2cb1b04f60b6a0b8c4450a0a092c2a5822707bd055e3638abb0e7e1cf438087e4829f2c543638d2f01f22aec222808f023226f40a781db142a05420a7ce4f01f23a7c1a88e8b1c6e327c2a38d690bb608540898b190232023c27b8135089e0bfc1b184ab0036066c2da85950eba0a342b9895d1962117478587411e720e2c78d85a11a3a055c21581bf0d1a09e42c7812d052a36a414e80eb1d92053a0a8c523107e1f04015414f9016227c2a7412d9c6e055c7208e5706a20e2c78d8b1b078e09ec4a08e931d4e0a244688f310d66147c78781dd0aa223dc3b18da881f32c643c78abb0226185408c808f1636111409d8363025a213c30a85f112b226f428786c7027e127c436839f047e056c49885c701320f140138329142a0ab41f880f911aa26a44b2412d962a11e458a84e509be0494282850f025a056c19687891262171c04a83c5004e0cbc019412d8be2213c570833f0b5e01fc435408f811e2c7205acb170d8e02d2084ce371ad22c5c427878f05f22c542a38d3108ce35c43a08d7d07c2361c07540b58e3205c2047cb1b11e60d446be8b170232117478589bd06c6143c7458b190e823ce41c58f1b022638dc64f85471ad2176c10a84f7157601c458a8d31032a049426f8467117a129c6b884e91b0e0bfc65885b507c216543ae828d011e3a7c2b980b51d1638dc64f85471ad2176c10a8b1b02262c6408c89bd11e613dc0388b151a62119c27482ff1ae206542da85950eba0a341a88363162e2aec26f8125117a129c0478e9f0ae632c43c7884f1afa117478587411e720e2c78d86130b4234744aa8e41037e1a3413c858f1b5211544588e931d4e0a244688f310d66147c78781dd0ba6154205acd931262257c04c8e41037e24ac3468d1d04f2114c2c788b11d263a9c14488d11e621acc28f8f0f03ba15443498da880fb000c35f8671052a02644988775110e24dc03e408f962a137c0898125162e1e3c427850f0c2a1f0c15a8141021202d4064873b1262023c1e28057030a05440a782008193032458a40b59636000c05a86bf0ce21f1c14a8099110d01c658b878f15761114427850f0c2a13ac20787470146179c38e814d0f820ab4001867104aa01c208cc69f16321fcc29b8113163a032e2568439162e1e3c42789b7163624f44798b150196047436381430c06282408c85ff110604b2181ce931d4e107c14482870aa20774181439f8bde213c31186c70e321e2c25a823f126202643f681c90bbe180c1cf88ed0a1905c658b85ef02e107d60fa81ce8163250405886108193064402a8184816b02d406483f2826b1d046588c9f1ae204d429a441b9a3a075c6b482f712a90b6e78589b707163c6c71b8b1b049a0b3c0e78e8b0d3a16fc450868d1c82202c72b88d112823cc444f82c38d663c3c28f4285934a198a0bbc43909be259a082cb13105e2c6c4c28a310b1204140484173962620bc58d817702e61c1458e427d9c9e15bc4ce8441017a216c2ca4173962628c42c4826b02e60b6a12fc25f1d261192089cb1d0e822c64089827d0c2a0e2c78d81151e720d8c589882f098a3c2c71b8c9f0a8e35a42ed82151a36150427482ff163628c41a8844511e6153408186bf0cfe1cc42e08e8b086a12dc1428b13006d0a166988cb10c4a106c3ae8e41037e0a342ba8da90ec622c474988e304f2163c142861516262c6c41788f3020611142a689b71462168416186a914c618a2142cd7f0af2154c14488d11e621acc28f8f0f03ba393c1424113963a2c641b184c5162e213c3c78b13105e2c6c51885891576)) (q (ReplayFast.packedGroup 6 0x108c25386bf020610b40ae8159100e1e243ad4073962a2c641ab844509be185458d8a31105e162400a812d045a1e3c55e884f021a188417a88f30a9a108c37586ed0d1e1d3c172842d05c626f404c8a8915461c0c0ef84cd09a20a8403980f507fe09343b383f0845b327c2a38b151a62119c34c83bd1c6e36a41098741196216d423b844f128e1d7458c802f1d160a3458d8015025a060c0df808f1c8235a468d8ec9162e35fc177811507c23a4c46380f910160a1c727850b023608b40968a310b123ce401e8f0b089908b678d838b1e7205fa108c211044f245c242412d905e2a8435682b9025a0c3443d856c84231a84158822c840b07740bf4201963628c4441840c83db2f6c54541e786c20bb20f0c515057d074e785844c826306fc4a5812b088202f442d41019cae38dc64f85471ad2176c10982150a8213a44a3875d120e17ec1ae8f0b0716074c78589b7071638dc58d8c9f1d16150c4828a9f111a11fc1a281011d2a218c09885e083a73a4c2a1415f9a5e2c5471b8b1b1c9e057a06fce370dbe39040f080df093a1b4446381d30a8507860758e93120212fa0d7c40b030b202c143817f929e12ca0afc5d302af23dc41c869b04f505466bf8c9f1962075c0af413d908620e43c3412f8ea60e4c1e88567151102ce3638abb050602cc3f140ef86ae1c241f583e707861caa060c079084502e62a9856081671dfc0774015818204f405c80b3002a2c640a88b1b02fe094c0c28157025e29b422c86bd11ca1f920abc0530d5e055a0c2c45d018105fe060813d002a2c6c58a817f163a21ec49e84df02862c4c49786a70e5d05fe22e80c082e32c5464f85471a62119c2da8741196211dc6c38da91141030609e80151636030405c80b310ed04f658e813d0752054458c8ae1002a04f422e882b162e05c458a86c3109a239c222833a82e309cc3108b1282af2c544158b17109a117430a86c305e904f658e8b1902a229b453b8b1b002a055c30a817f035e0d8c30a8ad714ee2b74531882b0572137c0c284a309ea04f411881a3108e073c4c6831d0cf21f1c0b841af962a04fc0a3c23110a2051a0d1c2310f41061615c84df06d105c626f864082af2c7458d80151632014c58a814d06de05c40a884450c2a14bc53d8a7714da243c4288053162a1bcc0a1830911e620ac118870702ae06140e782ad094a1cd418987c111261974145418584621c1c0a74171963a2c6400a8b1b0c2a0d8c0028b1b002a05440bf8b190c2a2c5c3bc882b00a623cc58a884d0d8e03dc5318add14ee29b456b874706ee050c0a7858701aa19443d583951079001658b8ac30ef220ac427851d162a0ae400284df04c20da445c817082ff14bc1bc8143025905c635f85d882a3054458e41659d3e0d4410240ef8d8e2164077415f9b0e07820a8c01502a22c644158615114505461b1801516362c540a884df1632209441582310f0a08d40a1868f0b66043445e89bd09ea07b41cd81e7100e0fc42c3870702ca26343e3815e82af23cc3838aa10c7d054630a8b18829f201c3f28439117905361b88b12827b185400283f2825b23f4589412996321e2c041411b8aa62202089c3bb091a1dda07cc35111c5023e1a8857480fb03b435d4015802a044c2978b1c80e335a464f836c802b005458e405b911a2a9c5088640807728fc0d7402d8fce1b2200ac03b153e26dc58d888d16321854089850f06c60054287803b153e26dc58d888d16321854089825b162e1a7c22e84f700b6049426f802f117a232c0bf88a50fde01f414a801b10761f4c43584e7005a0f1202dcb1b163200ec12d8b170d3e117478584f71c6e327c2a38d690bb6085426482ff022a393c6bf8363153e18543a08f3907163c6c0898b151a5e118c38c8d710fe2361c3ae88af06a232c42cb895f1c82168c03e8e9f003612ac265819b011e34744c7871f0a7609e42c780911d2a0e7475388d11e621acc28f8f0f03ba03e40b58da8802b005409284df04e622f446588a50fde0a540fd83a7088a108a00ac363065a04ec2878015136e264458a805b162a214454f8015136e264444686151572251409f807108ba127c2228129039e0c4c41e89e5114e1af4111811b146604b2038c69f0231016e22284230f2a0e9c1d0893106ea016c25684f700e20e1411e82370142082430082d908be2c9a096c2110a25046658b878f09d503e64c88019096e17d443540918b7236a2047cb1b146220bc15b826b057901f62f7878c807700ec58e405d87163c6c4688f310aea20042bd82810585009e30a8851093e04fc45c833b004e0ca450a8a0f14220ab41f886630ee626a441a403b8226023c08c84f7088a024407c83511d1638dc2a38d690bb6085458c8615163604d422782ff00fa1fc43ae828d022a35fc6c38da9114206fc2ba8e41003e139426f812519621174785813b0a1e3ce41c58f1b1c9e395c10688bb00fe0f540b6822307463a7c01d893100ba00cc34683c5014600dc13c81d11a3a163c2088e931d4e0a244688f310d66147c78788011d922b843cf82fd129224741a440f98a1e015402b8997034602842e3814d073102461a88e8b1c6e327c2a38d690bb6085458c8119011e13dc58d8135089e0bfc03e87f10eba0a346bf8d87022a165c4af81bf0aea390458a88511a5e32c4222845d1e1626f41b187411e72) (q (ReplayFast.packedGroup 6 0x3474f8351193e151c02e8d1d0a821a64658874103ae113c6b481e51626253413789551c6e39043d883bd05fe1d744838573162a0654698801501b23b240508da91afa109c20a88e10d1a202c143838b01be174c205410d953228b44c340df85023ce424083b51e163c3c21840d9963a11140068b1901be014c6978b15002a1e144158e37193e151c02e8d1d0a821a641de85a905fe35fc58b8e9f16262c6c65887410c2a08c4479815b0e0e36a4367894702a21a143ae8e410f621bd448384cb06a20d5c00d842301b22a8458d84d712e6223c45e89bd0c7d036678d81070c2a014c58a882b11462b5c3c2810d07c626dc34286f30de22a8424187b5106e1d4c1c9812f0cfa1b6445f81c9062e088c5138a3d140e1ae439080d8820f38dc7208f391d923a2c0df868d101612c4143817f1e16227c33588b108ea10cc1d8819a81df3c6c0bf40df963a005402e8b13001a35a464f8d1d0a82151c2d48d710fe222dc58b81151afe361c65887410a8a257c71b8e410f621a641de82ff0eba241c06f8f1b01c234bc1c584cb1d3e3b241a8801b1b52231c79c841511c21a3428b880b1e160a1c0bf80f3081607f42e640e1871638dc72087b11d9204940ca8da90c96238479c887b1e16145a06fcb17001a01740258b12817332c464f87410a8a231c71b81311635012e17884d70a6611141ab815b103a108c0258391071e0e3449881e7046e082c30080e101dd01f607d807c814304ec58a84d9024a14140ef40998a3603cc27c81fd06961a2c12285f8804f350c6a28843107206b446c875f164e0b9c2908942801b327c2a3805d1a3a150434c83bd16263b2458c80151c6e2c6c65888b70e8218540eb844f05fe02e43c78abd109e17c44ac80a1093e230c58e8e4f001a2c6c05c8b190c2a028458e884f1186127c00a8abd0f1e017458984c30242135c17884ad048200ac4de8935067a2a8c19d82590b8e1cec25a400d9e360e2c4db83570d8e01cc08c84b51e7204fc20c8e8b047e1a0c6d48947083612a43ae8e41037e2b7456b828d1cae03244a08e930a863c2c006851b1262171c04c80270fbd03267318e650afe070416f81e31651028658e80151632028403983511d1626dc79c838b1e3601745898b15032a04946988e37193e151c68e85410d320ef4658874103ae113c17f86151d922c6c47984df117a36a44a385e510f61d7472081bf1e160a3425f8e9311c21d8c55082310e0e18fa050c05d16262c6458d80a1163a2c54240823109b218540ae40a1963a38dc3a0805d1962327c4aa8e410a8e34742a0869903ae113c45b8b13162a06542ca87b1077a0bfc3ae8907163202e442785f1002a2af43c7886509b204946988ec9088a0bc406484af136e3c2c79c81591d160d441ab813b02b606fc6d4808f0ec615ec4588e9301f2202c2b18553127a11e42e982591afa0284299854b07c902e658c8015020e02e43c2822702c502e658c8615020e214424f8c9f1962017468e874103ae35fc6c38b171c6e151c2a08699077a113c17f8b131d9200546b485990fe204542c98e410eba1ec448380b9163a111426b805d162612b41788b170a66056c01582590142250c249822e81733c6c58e80731e723a2c1a881bf1c9e15d46d488c701be03ac7858e9301e61a5c07c81fd1a5e202c2638287017104861188aa10f0a20ac30a8851093e111426b84c3095a228c48781630cea26f422b8ad70dea245c441867d0cf622f436c81210bc60b5c5108146820f35fc58b8e37193e151c02e8d1d0a821a641de8cb10e82075c22782ff163222dc5898ec9002a2c54698819504ea07dc720875d0f62241c0838f1b071601cc7458351037e3ce46d4843311623a4c25f8f0b0d2e2c72083c10716390576550812511e626dc45e87070c7d041e02e8b13162a2c5c083853307020d5c196813b162a141426c8533024a03344b984a708f212241e1854b0f1207820acca9f11dd055e3c2816282670d6409981c48263055c2bc4073957226dc54f89050679017601b8b1516322c7426f8b1b146220bc2c4861500ba0494039884f0c420bd447984a70df60b9408186bf02ba056404c88750e6501ce7278e37162a151c6988467163201cc0298d691ae216d46d4805d032a236c7208e57163a00bc09d812506a23a7c34c84e9128e22bc74581310d1a0ef4109875d051a15cc764880b050e137c00a8b1704da141444f838b03be3c6c79c817e83bf0d5c22281df162901767648b1516322c74017835100e63a7c71b8da9193e151c698846700a635a46b8869909d2251c72788af1d1616d4098868d10161d0465883bd04261d741468357088a137c68d81831c82395c2fd8e931d4e08ac39b884f0c423ce423d86271e16128c02e82f1066d08ae58a8b19163a00bc0398e9f1d92327c0298cb11b5238dc69885b50306390468d87411c9e395c2fd889f06a2151c2338d691ae21a642748947115e3a2c098868d077a084c3ae828d0ae6202c1438015162e35fc08a822b0a1615442ae822d9e7211b20efc2f1020e22fc3c38451093201f2096c5510aba11b2039cb1d1632185458a882f1636162400a84df00e60494096878f157a213c17a89b711e6129c37586ed05ca05740ac82e3013221d4544412d962a2c5c0668073024a2c641ab844509be185458d8a31105e1a5c22f88f3065a) (ReplayFast.packedGroup 6 0x219c463841511c22c642ed82130eba241c7648f39011e013c00681bd007a2034745403d962e2c5400681b9012a38dc6d48b17022a35fc6b48b15193e151c69884671ae2361c4508e41042a13244a387b119621d042da8867118e105458d88e11d2603e42ed82130eba241c0478ec910160a1c79c8e4f16322c4c28585891462046c01e81d2809f3c6c1c580731d163a4c07c81850236142c092804e812b24f4046c257102901ae0f68a84809f3c6c1c5804a802b23dc07f400d802a2c64006804f00d62c6c57086230e32025405580ad011902562d58490812314cc26b82f10056248a046c9b705d101ae58d801516320034027871915c201ac3c28aa1053e0b14407406b9632013c58d800d1e7202544598015123626fc388838b00d62c5c0468c9f0a8e35a410a8d7f022a017c09a87f1040234746c385991c6e02bc58e85db05fe1d7472788af0b46132c7208ae1015a0fdc18d879f0446220c74f88510e321d04658862302760d441ab813d117e0fb404c8f1b01de34bc4c7809111c23a5407f853b1d4e0594745828702fe2a7c0f881dd096e05ac6d440ff9d2a3a7c0df868d01fd03be18d8b1d162e03341df88bb02da05f40bd823281332c7429984d709861c7401580a3124a0684339409596362c64006804f0e322b844a48b1b002a2c64006804f00d62c5c04685471ad208546bf811500be04d43f884dd1a3a361c2cc8e370bb60bfc3ae8e410f62241c2658ae10c46214438c82fd07a63a7c658891d1c9e395c04a8f1b0716203c2028f3915463a2c32983c706a206fc345868d12823a4c7538165050e05fc0ee855111ee15dc6d44095963a111426b82f100560f1c3c3408d8e322b8448989a5113622cc17e810a80d72c6c58c804f001a2c4c10084dc809f013c58e40518156029409c404f962a2c640068623002a2b84027878500a61524214404f962a2c640068015136e013c55d878f05562b841d5891b123a02640ca870f04b60d442228aa312d23a2c74f814b1c6e327c2a38d3108ce1a641de8d6909d20bfc1c58d7109be188c58d8cb10b6a1d0442783430b5e165437f8d1d12aa1d7472081bf051a023c34680511afa393c72b80950276111426f82f10d0e0cc401586690146207c38e83eb0b620abc24a848b0a5a03b4035811f0492023204acf1b1e7202544a08e931d4e0594143817f03ba15442e98da8812b12dc43180950c2624c2028c35f03d2014204ccb1b162604142c4882f1462276442f404f993e151c58a8d3108ce1a646b484e91ae21fc458b81151afe361c3a085b51962219c4af8e371c821ec400a8b1b1632003457089b707ae03bc6d480eb0a76028478d8e4f077a0bfc3ae8907099603342228e9f024a137c0f481950716188c09d801b06ae0e6408c8d1d11f63a541ce8ea7050e163c04c8e8b121210243b2839710760fe413382a70066028c02c86731e7219dc0bf804f04ed02661a88f1b022a35a42a881dd129e3cc41b9826906a610dc28f8f0f1e223c2c04c820682332c643118b1b130a16244178a3102060b5435f834f126103fe1ce85510aa60a1c10240ef9c6e327c2a38b151a62119c34c83bd1ad213a417f8d710fe21d7458c800d02e63a2c1468f39162620bc58d89850c46040c3ed82011a3635fc6c38b17022a00544db838b15c232c43a083d70cfe151474f85c112be006c1a88435096e390426581bf08a61a344708e931d4e05941438e4f11ee15440ee80ef088a137c57082f10d0e00ac02c80ff014e0bf44994047808e2c6a087c30d05520c6206cc4d708ae12b2020cf391e160104258405d824a012c020c3510d19003606c804116362c64006805d00a62c540598b1c80bb017458e40b38d8e08c455d882b0c2a26dc47983770e0e1bd4059810f029d017671b8c9f0a8e017468e85410d320ef4658874103ae113c17f8b1901b2213c30a88b7002a010455d838b1e360d5c1a8878f001a3a7c5898ec9163611146d4894708361d7472087b10b4615cc09686c71e720464097884f0c2a26dc3c78e371636049426f8121037e3a2c54f888d0f6e1d4429c890d084622f41708128825f34bc3b1841511c21a340c2889f0f6e1d4429c890d0846128417083a71e1623b42e2412d9c6e327c2a3805d1a3a150434c83bd19621d040eb844f05fe2c646d489470eba2c4c45b841b1c821ec42d1801500820e2c78d800d1d922c5469881950ec61054470812d060e3ce478584a0825b01041c58f1b06a2003474f8c9f0a8e017468e85410d3232c43a081d7089e36a44a38b13116e106c71b8e410f622c540ca8d310ec6105434683bd05fe1d742d185731d92238400a889f1e720612094c3a7074a22944cd41219d3e15cc34680a8823326dc4218839055e0b1c17387c114262362054c38b1e360494025cf391d9221ec2b84041963a2c64020800d00a62c5406c8615163608c4550805d0f1e2c4c26b88f30b9612b418f8707137a1bd445e863e8083017458c80d9002a0034589811900962c7429c861506ae1e3c22284d7015211ec21184ad0726207c020825880972c74745805d1a3a327c65887411ad2079471b85470a821a641de81d7089e0bfc06c88b706a200540068e9f16263b246d4894708363ce43ae81bf051a1a342b9880b050e012c6be85930ad603ac44f80df0b4e057c09640a986d602a40944119963a)))) (q (q (ReplayFast.packedGroup 6 0x14ec0af81ae80b714fc56e89b7021a0e2c26f805d0d2e0d7402d89aa80e700340048013163a009c58b8f391c6e393c64f85471ad208542648da9128e22bc2ed82ff0eba04540dd8d7f07163c6c7648cb10e8200dc5898d1d026a22dc2a281e505ee03ac72085a30a76038426581851a5e02e42054071909a11ac1bd404b993e151c6b485db1c6e2c7458c8da904263a2c00980271c9e08540068cb10e8200dc5898d1d026a22dc0f2844f0aae251c72081bf0eba22bc483804b037613fc58b8abb0195012e00483511d3e1a341f48e4f1cae35a464f8d1d03ca3ce45898b1d1b52009c009838b1e363b2471b8185113e00f46be80a9022a0d02013ce370a8e35a42ed8215162a34c423384e905fe35c458e801307163c6c58c8ec90012003426f8027005e0ff45898d1d032a14f44ae85950eba012c02386971afa128c79c8da91e16249c27f85d0809738dc72785471ad2085458a8d3108ce13a46b88b19163a009c0178b13032a347429e8595115e176c17f875d12ba0ff4009800907163c6c0068b171afe06ec6d482bb124e39042d180eb099614ec0254027963a2c540048445001a0d5c01381cb09f613fc211865700f20dd2013c00906a23a7c71b8e4f0a8e35a410a8b151a62119c2748b1d1b52251c4578e8b1ae2003401380471afa361c2df868d1e72004c2ed82ff0eba0a342b9838b1e363b240c2889f01d6013e6988b150e820f82023cb1509be06e4110821f001e21bc2c583ee804f00241a88e9f1d1638dc2a38d690bb6085458a8d3108ce13a417f8da9128e1d7414685731c9e22bc6b8801307163c6c764800d162e35fc0dd8d870b7e1a3479c8185113e03ac3a083e08027004c58e800d0f2a2c4c58e84d7015a12b2009c00906ae2c7422284d705e22c640068013006e2c4c013804f081e028c38e848f0959009e00483511d3e36a464f85471ad208540098037162604d422789471c6e3a2c3a08cb11a3a079445b8557037e1a342ed82130eba393c4578e41120e0fa4764880b050e395c58c88510716185458e82f1088a003458b8d7f0b6e06ec08a813d0132227c06f80bd1a5e081c116401380120d5c58e8445001a2c5412b8027038e072c293893b0182004a013cec900120d4474f8e371c9e36a42a38d69042a2c5406e84e9128e22bc58e8e8b1ae2003401381b9036e011a013cd7d1b0e16fc346880b071634c43a083e101d6227c2ed82130eba0a342b98287162e037c3a08da91d92002428480270459013e299821f07b1011e29982f1088a0d5c38e881d0846085c1c6818c804f3a7c0c4400996362c640048027016a002458c800d037606f40854027801a06f40048b1902162c7458a81bb03962c6c023893d004e25d44b7896b03762c5c31181bd109e17c438b83f709e20c443f64027963a2c5408583c500ae074426f8125117a2c7458b8ac30c462c6c4c28717022e1efc222888b064a06a40134047801a06f40048b19021606ec58b8ac30c462c6c4c28b13105e1f6c081804712ea0602023cb1b162628c42c48985008e052406d8117039d009e0898b1a801300340de8009037613ac013403d9ad225042ce80ea804f2c7458a800d00122c6401381bb162e213c30a84df037a20bc24d84ff0d1d009e58984ff1279002658e8b1b001a06f458c8071007a213425480951e722b7455e810d193e151c6b485db1c6e36a41098ec9042a32c409a87410c2a00dc2f88e4f089e127c68e8959128e22dc0f2875d115e155c72085a31cae013c697800900e200f400681bd1632213404a84d7015a12b2004cf1b071626dc2758073096a04fc1108219043e045474580c900120d0409d85bf1d26023c07c8185023611141ab88f7065a009c12140ad888a056c0248258809f01c401e8e4f1c6e2c6c00681bd1632213425480951ad236a409a8c9f0e8232c401b8d1d03ca22dc2ab8e411cae151c2ed8213042a113c4a3875d115e168c30a85f112b2127c79c8add157a04347648697136e3c2c0ac8e8b0b7e02b401e8071163200340de884d012a013c49e40ad9e3604fc1c584b50a86032448a4095962618541bd40719b522c6404a80731d1600f42f880ad0a8e35a42ed8e370426085458a8d3108ce13a44a3875d051a35c42da8195025606fc047812509be32c41c58f1b001a012c25380f91d2601c40848153043208740c340ad807a02543a08d3119623ce478d8e371b52151c6b48215162a119c27489471c9e22bc7648b131a36060c3108e410201025658a8095001a013c49e4095962a2c64589803d09c6003442787d7112e013e12b815b0092205201ecb1d1b52327c2a38d69042a13244a38741007a00dc5898cb11a3a22dc20d8e371c821ec42bb88e106ba176c109875d120e2c6479c8b17022a35fc764808f071601cc7458e9301f2013c6d48c9f0a8e35a410a84c9128e1d0401e8037162632c468e88b7083638dc72087b10aee23841ae8b1900e63a2c74980f90bb6084c3ae8907011e3b244058287001a2c5c0db81b91e7204546bf84d702663c2c04a80731d160e2c42886151d9238dc06f811b1c9e23dc05e830f0dee016434581db07e502566978e4f0172046c226404f9e360614727811b017234bc092804a807b2c747278b171c6e36a408a8d7f1ad22c5464f85471a62119c6b88d871142390410a84c9128e1ec465887410b6a) (q (ReplayFast.packedGroup 6 0x2643a385250bae28cc36285e70bd62184431832b1b5212f41dd8e4f01523a7c1a8863b1ad234743b4821500be086c34087af11421e0436a81f30d1a0f0417f875d005234c441c89091d1624540228ea702ca3c2c1438443196225f449388c711ee15440ee8425008600f40238f2d04ca1b2c1a983791e3502a635b8445058100263c78ae10011012e26f804b031d02964db860a814308e40fc80ed011e2c4a04cc08d012e03b44db860b00da21143ee8140812b0d5c374406f852a13c2034c06900dd0086010801d032e1b32049c42f0ed901be03781f8811f2c645708008802310bc008408d81862c6203ccb1915c22c6403c8b170ef2030c58a879b112226dc55d82c50b9d01e61ad8b1d0d3e11c423982d0804b247c71b8024804f1c94013403d807a049c132404f809e38da039c5ed111501c61c5804280bb024c20180d1016d016e41183da8033110405e80190af9014e4688042801709740054051818e118442b86de8033110400c8754809f2174123404b8286012658c8ae10c1d011e798835480873cc433040419e720ed201ecf390aa900a623e8572804f0ce42b940258a021ee2011c9411d29004e14a84ee801b135c0bb400983022c62002cb1d1636004c004800502aa2c4a002c02500462c6c0098009163220ac2ea8991001a185406a81bb162e1aac15186e706fa0012012c0130046002458d8b190b0200340de810e8047003401281bb001a009458d801300122c6430a85d5132220ac06a8053162a2c5c426837701ee050c2108022804b2c6430a8b19004a004c0048053001a06f44158b1b162a196c2ea88df09761a140a18160804b004c0048aa5004a2c640298b15163616044c8800d037a056c44684c10c32120c4db830908921d4c1c186e2804b2c640048053162a2622009cb19004a004c1b18b1b0012053458a8053001a18540dd8004804b2c64009861506c60094004800d163606ec002402580122c640298b151056004c00681bd163608c430a8685028623cc2108707004713fc2528806802b3a7c1a8868c802700340de80131632042c57080091636014c58a83090df21c64162401380262c5458c801500460d4474f800d0012327c2a384630d320ef471b8da904260e2c78d8b1b029a34bc74581bd196214d43a08037063e02cc22787f11a3a1bd458b8d7f0eba054400d828d0ae6041a011c009090a245c0ab4015888a004c58a84d716322c6c004814d001a18540ad81b1009203642568815005208c438388bd100d004e0048b19163620ac15c84df0026185434b8369073623cc0d1401380a62c4c518821080132c74009800d037a002458c80150376096c58b401592122b84416400980262c645708617004600340de83871626187c2c280251c6e327c2a38d690bb60854011801316322b8400681bd070e2c4c09a844f05fe002468e88b719621d046d489470eba2c6c72788af083639044838e9f1d1606fc1f48e570c2e1c6430f82c5088a121c4138f3910a20f4c2c2810d06a206ec0358537002a0d5c30b8b1b130a0bc426b809109860264198871d01da17f444488f512d614a200acf1b0716164455a8aaf0aee16dc4908014804b2c5c01284ff06f22aec0654025962e2b8458d8719023a0bea011c0130046242458a800d037a137c3ca8b13024a009458c8ae11059009627f84a28047009458a800d004613fc49e402380120d5c2228e37162a00940ca8b190026003401180471afa3ce434b893d1e16009c178808d0086123c1ec402786a23a7c7458c9f0a8e35a42ed8215162a34c423384e905fe35c42da85950eba0a342b98e4f115e2b843a08cb11e360e2c2c8891b123a0d0c68e89551c82395c05884468047009458a89b700120d4474f8e8b1c6e151c6b485db042a34c423384e905fe35c42da81950b2a1d7414685731c9e22bc4ae8013001a06f458c814b15c2185c58b8d7f037206dc08a80a11b52013c0b88f1b01d60e2c720853b1d26059475382870b1e008c10082d31266014412540239e362c546d481150276065426f874119620d447458d311d3e327c68e85790aa207744a78f3106e609941a984370a3e3c3c7888f0b040e12ec3ef8347060a008a012c00906a23a7c7458c9f0a8e35a410a8b151a62119c27485b51c6e176c17f8d71162609f414685731636004c4c28617163220bc35f81030d9e0c5433f8f390e8232c468d81e5040200340de814b15c2137c43d84a31e1626f427f8025068602ac05282e8804b393c69885b500120d4474585471ad2085458a846709d235c40068e37162e35fc3f881b90036170402788af1b5202340cd8f1b0c39004e00681bd16322c742228027002601cc1ab8abb00e22c4c01281bb09fe032a012c009163a2c640098027088a2c6c025800d037a01cc1ab84191b52327c2a38d69042a01c468e854109d2251c6588b131ae21d0445b82f71c6e176c109875d1c9e22bc2d184cb1c82395c29c804907163c6c7648e9f0ea224343018685104e016c01e8d7d022a088410f8341001e0d7430083ef004a010201ecb1b00123a7c58c80131e362c74013804b00e600340de844506ae01c45898e371c9e36a464f85471ad2085468e854109d2251c4578cb11ae21d0445b82f71c82395c2ed82130eba168c26585390ea224343018685104e016c0f28f3907163b242cf803d0536) (ReplayFast.packedGroup 6 0x1be400781bd01ca009c0038005014600240058b1d004a000c58a862f15c2003c07281bd0df204ec0088417169a136c26984d7002e17a42f78ab900e60034301813f03e9005e04b804b162e008c148801b002e0734015853700420cf411b81ef109500ae01f871d07ba0c8419381ab00ea07ba013c4ad004e105c5a6806f008e1ffc1d74027804e21cc38e822301fa1bcc2cd845a804f2a8c1d7807b00c1003e57086f900962c5c035810b0b8614dc422800f01ce18ca012c005163a111443f4023852203b439685c31089008629b85c9037a098a008c7970c3d002e58e800b000a01e4200400b8016001400880bb017e18cc00380e500062c540008603037a00840018b1500be001c07280010c060b24002862f014613cc17e800f0c8a2082010c3c50452012458b4011800a111443f400b800a002c238847306de0b42005c003162a14bc4288009000e239420381430de21bcc2ff844506de2b8400585eb0d3e2c5a005c62f090e2c6c03980a30106177c19580fd1106088c1ec85370c7214ac20e8b170f7a04dc01d89a30a222822004c003162a00840018b15000e03a4002885112de25c44b4891b0f2e0bf40c9859b0c8619b2003c003162a001c3cb800912d20fec1624009800e1e643cb802b0012186c58d40098012001c00285f300563c2c3c2813b0f1e2c5c0de8291078e0f246588503000619642d48d2f001604546bf8d690d021ebc13f899d1c9e2c745708e9f002211141ab8351012236a478d88a1136e0e2c3488027002e1a2c016864b123e009400a82790b1e01041328353008623440b2802311ee38da016c97d0f2a3472015c007000a00242f98f0b0f0a04ec3c78b17037a0a441e383c91962140c00186590b5234bc00581151afe35a434087af04fe2c544ce8e4f163a21445708e8b0056001c0018b15134a0fec17e85ef163500ae74f844506ae0d44048824f1b523c6c450838b03d6005413c858f002201041328353008623440b2804f0c96070c4be4017895608ec29b82628023006c6a18d45108606b40cd81b3124a0e6404f805d0a622c9a003c003162a00840018005162a18bc4288ae1090e0134002800900062c543178ae1005a2c7401c848717ba2a1c55a81b5033e2a8c4cf801109a6136c01e8045012e2a7c04d809301ea1f1c21783570276212c58d81ef000e0ee2008c96b001200140018b15163a00e45708bdd150e2ae429b844500222c6c01582230bba051400b4011805a000c58a8b1d06ae12ac002842f15c218bc2438aa100210136322866e808b2a8c456403d95c22c543178a870f5a121a01ccae100d500b6001840f1629005e57085ad0a0d0046551809701321e9404d40098012000c58a86c700221e3c55d844a80232c74004800500f206ec295825b002100260048b1680230dbc00887f3080201ec1684009800a13f434f4003801201141ab8ae100062c5c014804d000a022c1488097136e04ec21780cd024a2c7426f8445003600b402a8399002e06f41f782eb0f0e22fc19880ed01f601f40fc85c300420274228402d963a137c0148325097205b41f7855e80432b8442885a50ef5005e10183cb01ce0abc3c381c500ee0eda004c04500062c5c0028291136e04944858a9f001200b400b8191163a00bc010402d800a00a40018b17008a00b4148809715c203b4396897b080900b657089090eca249458e4021887602b2004c01b1639000e1ab8029010a001400480110f8e10bc3c7808f015e025c03385b10a1e1d8404380ad10e2008401f8291024a05a43e4884f000601341568a130bce1fa427f847100c224c401685d6804302140148005012e10bc004806707ce0fac287813b0522049415780ed0eea01b401c802109fe135425140098f1e2aec570806b12de25a44b18005008a0d5c042842f0156213c31780970f1e2aec5708b1d09be1114004803d00fe0acc40b403d807a21c40528055055e0232052c325014a1d84049834d09d900f604b878f157626dc305803d0ec216c405640af8522049407984bb05ba16f40b340ad852204941e7858c81571e3c55d8ae100d6246c48e8342810b24245708a9f136e1e9a026c00502462c72022cb1b008a2c5c3c78abb15c2244c00289a50f8610f414e81110c8e0b2c1fb4045808a06ec0de810a808b02ac0028b1d02462b8448984df00520a440928b1b136e025c0ff829903f61e7407a8045017602b41528085117a083c10482cf031610bc02640ad83aa26944b083f6808b001458e8123136e2b844898ab9134a137c02283c5095901164b0804507ed02ae551850f01532b8403740a18d4609c204cc84b010e0eba046c0a511ae0eca01ec78f007a235c425406f92261e42033c50f06b60eca031c9b71181007e5478a87037a14dc55d801e803335a400c405f95c22c6200cc9150032013a016c23f005a2c5a025cabb0615011e40d8790808b24743cc8a84807b2aec4bc4009800a02544db800500122c5401e809715c22aec3c7860b008a1b94589829101da21140fc8251083901165708009162a21343fc403d95c21e3c55d8079113a1e6c546891b123a0b143d98603099d00e6033806303f100a60468004801300143c7808d012e02544278ae10c5e01bc55d80a5014235f40368f2900d21dd40ed804b00122c4c076846f03f20f340b4884100ce094401c8b1b1c6e))) (q (ReplayFast.packedGroup 5 0x1e64445400b804a010a003c00503fe089414a89a68003001474f8011009235fc0148d69162e04541e08e3716362b84001861701162c4c68d8b1d1c9e36a4017876904263a2c10a8351003613241cc89470eba093c0098143007e21bc2dd803300b205bc0bc80011e16029c6588d431a620bf44db80c512fa00341fa8007001600aa003c03d0c96001c42a883104f20594753892101a6005a009c0051d3e2c740018b13005e3a2c1a88e37009235fc0148d69162e04541e08da90426346c3b482150992251c3ae824f0036393c045803100ae32c40628039008e1b5400a80130dca34c44be801902ca0a1c02d8027000a11a458e4013800a2c6c0018b13163a012458b802f003600c402c80a7002200a41cc8357085e025c26f80cd0c2e2b8401989b7003e007401a802d002610fc499817503321464034401f800a025c157801f0766008405082c4805b00a40de82fd0c0a00b43b782670076125a01ac00500062c4c58d8a3100922c5c4db8b1d005e0d5c2178097088a2b8445f83b71096088c3e381a70f3e0b140204031800a012458b801100520e6458e8003162600bc1ab842f012e111426f80cd0116185c58d8ae1041a22ec25c8223006a001458e84451176088c0018b1306ae10bc26f8617000a1bac37682c50dca025c0088b1b15c226dc3cf801f05fa00c201ac033136e28c43cf8035162e00a407d804b000a0a5414b84e10e522662025c0e3038a074417e843f006100d615781cd003e008442581d912c625bc06b80630f9500ce002842f012e146c30680f111e20672018c93300c9004658e84450096000c5898b1d00922c5c30b805509be2c6c57088bb0062088c01a879f00662144372862d002218d2025cb1d00aa012458b803f800a2c7426f808b088a00fa024c0490f1e023a024c0031625011e0148d691b52393c01c81ea804b0014014838906ca009200fc00b003d011600580a88087002c035404180160b3201fc4b910dd00f64578d69018e16fc00a4017884a15640388016800f35a4028800680770a5439c40279e363c2c1c5802680732c5c6bf876a803f0abc0e6884b003d00b63ba88d30c0900ae5498a87055624740d28292804f163c0298017802e002c020402595760e5a011c097013100460088b1880430d9c3e38929076d005e1328353001700140058b171632213c3c7801715c2003200bc3231639003e474842f075a02240408332801b185c001858280170014217850f163a00141b7808b019e1ff41804009837a06ec08540078daa0062001cb19163626dc004800b15c2012c58b8003162a18bc00280250022105c5a680bf05222c7400380a3012e) (q (ReplayFast.packedGroup 2 0x404a800480032c640008b1500062c4c01b4001963a0004022800500922c5c0008b1b0052000c5898009012e18bc489801115c22a8c00580051546000458d8003162600bc21784df00922c5c0048029012e00440538059000e0e640118413001d002e0058005085e0d5c011400b873207fc14a837f0016) (ReplayFast.packedGroup 0 0x163a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000000000a00000000400080008a014000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000000000a00000000400080008a014000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000000000a00000000400080008a014000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 74, 76, 85, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 243] 0x804a00000400000000000a00000000400080008a014000420000040000000 hsat ?_ (by rfl)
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
    exact (j16.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

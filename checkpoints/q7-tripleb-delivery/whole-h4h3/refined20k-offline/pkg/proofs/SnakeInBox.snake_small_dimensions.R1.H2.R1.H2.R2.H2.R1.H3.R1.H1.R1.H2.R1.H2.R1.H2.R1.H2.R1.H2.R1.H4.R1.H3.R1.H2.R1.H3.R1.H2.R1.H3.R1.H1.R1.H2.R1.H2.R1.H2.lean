import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfedf625e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x103e00260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5a034)) (.fork (leaf 0x10e195) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf7de825a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12681c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0xe618c29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a25449815) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11161b434)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181e9)) (.fork (leaf 0x1e61dc39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbbd702de)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10f18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12e8ac)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145683286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b736c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe75c7250)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe260)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x10e1a1) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10de14266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb6d66234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11361f26a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f725e)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61b43584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5d03a)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf8dea25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728e3)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x160eba572))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x111e1c436)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xeb5cf252)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x123816)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437851) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb836e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a432)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c448831))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d8aa)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc7d8830e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf63ea)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5b036)) (.fork (leaf 0x13e2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12689c)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x114a27)) (.fork (leaf 0x1021e43a839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb5563234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d18f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8dd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd2d9e33a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee39c53867)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfadee25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb824c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3a473867)) (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x87)) (.fork (leaf 0x16a2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10de14426)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ea394718c5)) (.fork (leaf 0xf61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11b806)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b264)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2026a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xee1cc31833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf15db256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10e18d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf95eb25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdc5b1360)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23542c855)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10d613424)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11318f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc6d8623e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13583a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x130830)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe05b924c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11161b268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639471863)) (.fork (leaf 0xf61bc3686b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0xde1ac2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdd5b3364)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x124898)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13e25c4781f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4728a9)) (.fork (leaf 0xea1cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc8589310)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b46f1448990e221bc4bb44878daa25a2136cddf04da378223cc7dd08f1120e48e8976839307244af447b8cb2258a23cc58708e71ff43e244718e921d2c4bb446f9222246c4bb446d8da623dc425446b880e271420444518eee1fd43e4444f92c62484328444d8efa08e213fc49d12d509e613f8279046d112e11e83f10db61d02220c95f02ca116c15e43ef85120fba21fc165080110ce47d88e6885f0d741ac823a885b070c4af4423801224dc468891912a10ff633883f087f71cf4505874087f323ec47e832e87ef25ac4768a1311d10fce415882d04710fc63a6874704790c2e25f849886130c24185823687df0a0c11b43d992c612fc046820287af12fc260865487ab0484091823a87a7130c24c43c189320bd61828303046d0bc617a82f1046d0ede03d80de87670eac04080de85ef0be417b8236875b0b24167823a8753380470842bf857e310a1d3c2bf18810e8e15f8c3e870b0afc61e4381857e30ea138c27116b10dee1388b5686eb09c45aa437384e22d4a1b7c27116a109d613a8b4a868f09d45a4434184ea2d1a19fc27516890cf613a8b4284ef09dc596433b84ee2caa195c27716510ca613b8b26864f09dc592432580162c7218ac2b7158d0c3e15b8ac4860f0adc5614301856e2b0217fc2a315490abe1578a9485c70abc54942b185622a1a15cc2b115090a6653b82b9053229a2170c2b914c90b7e4ad853085b3255c29242d78eee0b463fa87c0859b0bfc11b42cb8d9e21cc37b42c3849e153c3b68544857f30dc0008c38857b06fc4af42b3822600ec08c42ad80f601d2155c82f106208e2150c55b12c109de5908263164509d659f8b4102cf059c4af4273965e26bc5984271969a099c5a7417d961a2c2c4d58ae281d703ac57b400b80162c1c57b827100160ad415b8b0702fa2adc5638ad900160adc1518b0702fa2c245778af115c62b5456282bd156909c656589a9159905f657b8aad13422aba005c2bf02fa0adc56482b515760acc55582af153609d4139827705420aac138800b1c1e3834515400b801628e2138c271148d0aae1558a5085430a8452f427784ee29ba139c27314fd09d61568a8c82fb0adc15a82a3055e0ac456e8adf15962b345638ab715722ab45538a95150e0b0c14c827514ce29a45318a5702fa2952161ca7701f629c215fc2b7056a0a8c5798af515c60aec56c8ac715720af65528a9d13362a7a15dcae31596269c56642b98572294c1258a54857309d452b42b7957a099455f42b585460acc55442a3856a0adc151829904ea29e453d8a7314ce29a45318a5702f6295215bc2b115110ad61578a9685670acc15882ad15150ace1578a9885632a040018a82855f2a3c1278a90855b09cc1518a7c84e709dc1398a6c84ef0a8413b8a5c85430aac1508a4e85570aac1568e0d1c1628a2156c00b146d0aae1388a44854709cc14c8a6a84e709dc1398a5a84ef0a8413b8a4c85430a841518e0b1c12289a151c00b14690a861388a42853309cc13a8a5884e709dc1398a4a84ef09dc14c8e091c0e289214cc00b146509de1388a4084eb09cc524827504ee38147018a2084ef002c517427584e228f2139c27304ea381c7028a2284eb002c5184273947e09c64ac8a3a80172554516400980122794005426f8012278c005426d80122784005426b8012277c0054269801227640054007801226fc0054005800a261c0034267800a26140034265800a260c0034003800a26040034001800225fc0014263800225f4001424f800225ec001424b800225e4001423d92b6255c4b9423b92b225544b8423992ae256c4b7423792aa25644b642358016254c0044233901a002a118c80b0015085637a800683eb1bc400341f18dde001a0f7c6bf000507b6300800683d717fc00341e18bfa001a0edc5fb000d06f62fc80068367178400141b18bbe000a0d1c57d000d067e2bd80068337150c00341938a7e001a0c8c539000d063e28a800282fb143c001417b8a1a000a0bcc0070a1600120bbc0070a0600120bac00309fe00020b9c00309fa00020b8c00309f600020b7c00309f200020b6c00309ea00020b5c4f1001105a6277800882a713ac004415189d200220a7c4d50011051e2698008828b13440044143899e00220a0c46f001104fe1ec8008827b0f5c004413b87a6002209cc275000904de1378004826b09b4002413384d20012098c267000904b61318004820b08f400040f384760002076c2370001035e119800881a305ec00240cf82f20012062c177000903060ba8004817f05cc00240a982e20012053c16f000902960b68004814705ac00240a182d2001204fc147000102760a18000813705040004099827e000204bc13d0001021609d800080fb04e4000407381520012038c0a7000901be052800480db028c002406b81420012034c09f0009019604e800480c7026c00240618132001202fc09700090176037800080b701ac000405980d2000202bc0610009015602e800480a7016c002404180ae001201dc055000900ae0298004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc542a68df6862b0c546ff43a98752156c2a68df48ab70c546fe44cf899e36dc2ad8dac899f133c6e045618ac236d42ad8daa8ac3133c6df45498a9236cc2ad8da88a93133c6de45198a32157469d4519895635221d3c3a70aba34e21d3c4ab1a8d0e8e1d1855d1a690e8e2558d42870b0e141d1854118c10e8e2af8c6e870b31c463d437586ea0e142a08c5e870b157c636437598e231e21b9c37306ea150462e43758abe31aa1b9cc7118ed0d061a083730a82316a1b9c55f18d10d066388c74857f0afc1a0857d184d0d060038c34867f0e9c19f857d18490cfe0038c3286530e8c194857d18450ca60038c3086030e14180857d18410c060038c2e85c70b8c1ba82b1166e0d02171c54316c50b861708373067e0ca459a42e18a862d8215cc3010a32152417182b905c215822f8c5f112c10f064b584bd07810526131818b02be05222b5c0010dc21b02298c4bd0ad50236000853080eb093c056808d00e90bb6127807b05da01d2165c0050595184e1a789c506a1182e2cf82c28c070d4c4cf834c815709940554499893225aa251c4a312d5180632b89628bff194c4b145fd8c5e25822fdc62d12c117e632a89628bef0004360426b84d62352276c84d12d109be13784ec8be71a344b244238ff6108a11fc001047d0f6e131814884d309a41ed45e984ce180a2f3c24f00e91796125802c838b07144af41c18382257a033c00300cd081e1038962841308244b14205840a258a105c20b12c5178e42789688bc321444b445df90a625a22eec26f129d176e474896a8bb323b44b54009801225422ebc8e512d5175631589608ba721244b4454591d625aa279c8e712d5126e24d896a88f7093c2a24415801213ca207c40f082a25d2195c9630cba11ea183c9691182142c28142b186560ac458a8b0d161604a2158c5d5060e174c1588ae9159e0c0428c854905c60ae42b082e114c2263453145d5860e2b8c57382b10ba72b2c0598acc8ba30d3c217835b06ae07740ef89748b9b1f5c2c887c2851b0a3414982368b9713240b282a28b6f02ec05c82368b6b257c0ac81cd039116ce1138049022511b623689688b631ff43a045af8162049c07045618ac229d22aac5551ba916a62aa8dd2860f0c1c58045498a922a8228cc5191561169e4b18093044e080a2d2c9610aae164e4b0865f0c5d163e45688b3090516365f0866317c5162667a87a319ed160e11783cf0b8e04522c0c7dd0f8515fe159823a8afb30741178c1a8af72fbc5f88be117c62f544de8bcc8af3329c3a78ca88aef19444b1457581be269406e456b84be102a2b3c16508111546042807d0579149e3f887c08a4b155c3f4850f87e2149411e41c7838e257a192c16112bd0c3e2a8854b073a037a185c30b12d50bfe26482028577117c0c18442856f252c293422f845e257a15ac60d0c1e08e2151c4630a1d09de45a871484eb258431989fb0c5d09ce4b088f90bd618aa04fc09f020a08da138c76d0ed208e2075c117133e0472074c35b06ae25d205ec7c5141a1f02005c2730ace09c413a82af167a09dc18782ff00160a8c15a82b7163a2c2c58f8acb057603a45658b0b153a02f2074caa5157203ac5658b0b01d22ab2075cac7156a2b1456d8aef01d62c0a17fc2ff15aa0c940be8aea861f0c940be830f15de2c140058b1e8acf150c5b3427396f22ddc2b3827316d1159e1578b39068e0dec19dc54316c90abe19d8567060e2c14157830f15e1159e58d830715fe2bdc58c8b0d135a2c2a183c2af15da2bac15d82b185322b42157c29905fe2b5a14cc3070ace15ac15782b10ac20a622b5c5491545159e28c8ab28ac329c40288a72800f30a40038c2a8abf318c0028c648abb34c41e78d2e8ab725a46d388c31b4915564b48dd10a16373a2a6cdf104de37ca18acdf9001237ea187c2ff15b60c5428c82b5156d0bfe187854d0a920bfa2a6c5191569152654e8a9f0101150e5ad89650c21150662b826118a9080e10189628a7f258447c85ef0c5514f64af845b0a7210bc29dc15b039a071a29cc95f03a201142164519955a025455741c38fba146438641bf92be06fc05181c28a6f08f4132823a8a630964146823e8a4b1b3438a45138a26235c25145238cbe19741f845218c6225820f8c969042a07c442644139b06104c6c2451f92d2213c50388508a37145c33984708a2f19d433c83f08a2b0b9416d823a85f7022c11d42cd85f60b32106c20d12c5144e2858968893f127c4b54511869204c41a7450f84be1002286c81b103a08e2285c90b12c114261ea803701c1141e34d869f007a0382028c05112bd0fae1f683eb046d1416222844712e9140e42589688a03360c43b8d8489ff1ebc3d8823c89fb1f1c4fa87c8880b102c4d9840489f71fc43fd897689f3250c3bf859f0f8111363bf844c89ef248c220896289eb1df43e144f18b0e1f2a277c58b0efe1f0a269c45909a513ae4b286b10d1907be38d81ef0e2113a64d881c489cf19b44bb44d7972a2ea226ac7fd0f95134e12f82c68907244c24144938fba124a268c95f039226cc21644cf9b7209ac6dd44c199ea0d7c67b44bb844e047225ac913123a11c2258cccb19b912ae69e82691a7d12466ed8490894b1b4c4b444a187ba126224ec9d10941125e32c8962892b25942c889430d19124e2c889430f8909b61368de48923)) (q (ReplayFast.packedGroup 6 0x1974393484792c219742f68520908b230c4b441e18baa07842fe424792d2091c28188b48fcb0fc43f2823c819f10042048257019e08ea421c3f1047a1b3c38a4841812e06ba335cbe10cd62f8a41fc15b08110b8666a8ce919fd0a664b085fb13ee17f20bec29902fa0b8241bc07f0dd90ea6217823b00fe0cd215cc3a9007e0ae2419c89d113613ca418cb8f03aa2e421b5ccf506d633da415c093022520a619d837a8bb7132c25e85da90472edc5df481f8786046c28883d4902f20bc362466f97c219bc5f144ff99ea13fc67b46c58d8a17da407c46512bd2036148828b046d202e41e85d490131cf4504873e900714b439e4801988a121c62347f79a3e0ec4690446d92d2206445a85ed08d9176e2a28a1f0bb5198632d86608f03258c32e87808fdf1b4c13b47e984ba10120f5c1eb0a411986330897680ef01dc2f3404d809a1c123f3c3f1047a1b6e36d87428fcb1b3c38847e39af6363a3ecc6e7119a1d0a3decdaf08ca36c23dcc6490c8e09b4325833b09220dea3dbc6df0d8e206c2fb47ad8cbe08f23d5c54f08f51ea61f8823d0d9e09da3d3c5570f111e9628181eb0bbd1e8e0f681db0c011e7e45a819b8da61c340cd87148f3b25a445a88110f2515be2b7847a860f25a436985ef060d1e6e4b184c902ca169a0d1c5d5034614823c9c9690e261d423abc3fb0ead1c7e38f896283ff07ec0ff82bc8dfb024c1a440b78dfa1be42ef40b5816a02dc11b4209919222b44544207840e26c4104478b816a02dc377478783d2079c36647838bda22142e947818bea18023b7c8cf001119a637681a88ccb0fc433486648ecf27fc2f946d78d861b5c2fb475d878602c41c946078c0e181411c475b90660fa44b5475982c20f6a3abc1650992172c3a0873d04c2119420046eb8b6e1baa3a9c23d07e21b743a1475192d2177c2f086cf0e8b17b411e41f58bc207d428147358f9e1f6c24447278bda17ea392c6c70bed1c7e2b4865f0e37125c4fe85f88ad720542b541dd898613342eb41d783ae0774217471390e621d411e43e387c60f744b488f909e51c2e11785f2841b258c10589a3041913a64af84e9085915ae364856a8e13088c11489748e0f091411f4705805e02dc0c085e48e07097411f46ff8132025c24c46fb92d6130c24c86f783d2079c11b46af8d5e1a542f946f5839a074421746f3844217ca378c15f07b51bbe1f383e5046d06960d289b5034d1bb60e681d104751bae1e183928a17142c4b446e9806206342f246b98dc21b8c22d83e10d711b562cb847a8d9b0a5414b82368d97208441182388ccb11c433283f08d83208435fc6df0bed1af62608d028d77039c4cc80e08d7313240b184008d57357c6bc46a99abe35ca1d1cd511a4a0e8a328ccfb1a1d190e2a08cea8c7f3344675463b99a2339231bccad1985001e0038c968c6b320c64b455f990632721c0c3810abd18ce5f38bfa8c632f9c600462f8a6e2f42316cbbb17a118ae5dd8bd68a1314245d44327864e2e1a312cb6d170d18761938b808c372db45c046198aba36243218d708abb15743218d748abb157430c863f1aa515762ae8d608c3318541d1863b1a4d18562be86371a2115f62ad863519f9156e2a0863319cd15062a0863119a515061a0862f19890d06180862d195d0c06003857d1931001e2a083010682001c62645418a823212180c555060218ac60945558a9a18945fe454d8a8618745f445438a6e186c5e945378a6e18645de45378a1218545d5450986de150c5cb436f864e0dbc5c142ad849e004c17b82ac864f0cf41938b6e85cb007400d80b10a1100b6007800d0496012c13c802c85b70b943aa875f05b614da29ac94d0a690a6614c865085c30a6457d82e10ab62c4a19ec299067a153457e44cf899e1552326c4cf0c991926324864c8d4f36046ca46a59afe3652350cd811b251a4e6bf8d928d2335646b6468f9ab235aa346cd1b0a311a2e6798d088d1333c4684468799e6341a341ccf11a0d19fe6658cde8cfb328c65c4679994a32e233acca3197519ce6528cba8ce30e1464742bf980e0afa336cc09057d19665ef8bf28caf2f745f9465597be2fd2005c00b1745194e0058ba08ca32bec19e42998ca20a645694651959e2ba218acde906290dee6f38314868f37a46f6433b9bce37b2157c2af17150b8e1578b8880170abc0058b8c85630b8c5b842af8ca20cec1bd834705620abc59d465185c62dd2327c2e316e50c566f5831484db377413645559b9a1552326cdcb0aa916a66e485a88c97371c2d444cf9b46133a324cda1099d15866cf85608c8f36742b045499b361522322cd990a91190e6ae855d8c7e353a28ccd2d0a310e9e69583a6895734a4255855d1a6d12ae2558d448c7f18ec31f8d230aba34ca31fc4ab1a8118ee686863799f218d66718633999e18c6660862f995618b664a857d8a8232021c2cc5307090dd6628837486e7313c1b9455f98960d022a0c0070afa157c624854118b1157e2af8c668afb31c463942bf98320afa19fcc17067d0ca660a83288703304418040078c560e040038c0f0afa307a003c007185918ae5fc862597ca18765e7861b977218665d386159726150e5bf836f864e2daa19ecb1105c10c9e2ad854306de0cf45998b0f064d150e2a18b5e8ab72be42a6cacf15c90ae653182b88753298415c43158752) (q (ReplayFast.packedGroup 6 0x24c44b080810a96156447c86070b0208e419988e30386036c06c891f108a19a2060c957064a0f6a01bc551005613944b2894908fa122c242848d12ca25542c8814b029a25a44b088f9018200dc0d1891f12961c4a4bec9c1066524de4af845b126e22e24b6c45b0801247e4af807d0836256c48f896512aa1644096896d0ed625f4198491f923e1ddc301491f91de247c301497d810224c24adc45b081115464ad802b09ca25944a4847d09161214247848d0aa225e24bdc5a10b3e08e24bcc75912bd25ce08989a502291d660c5875892671f7c3e983328aa3238c46c89650aa216842cf82aa8aa301f4042896512be1f0c3ef87d3066e0ccc243808112c225a42a888130be2211448685d508b6102409b823b0dda00d4496455192d217c42e944a5890e12944ae40c1806e204c4b4403792be01f4042896508b6102420080c1026608ec01b89330ece08bc49b8550926702144b286ed08922584496893292e3098430146e38bee1b7c371860292df1684131859f0472121c4ae86c912d125b63e185cd0fbe0cda4b3c34f13860d324aec33713320cc2486c157121a055c1ed818b12bd256e4ad896111f225a2303c9650c0d256e245848f030e256c0a6896909da1784502495b87b605844af495981260d3a4abc18b12bd255634d89608b4711242d1495390f2252e001823a921b0304204845b12bd241e49088ee8dcb0c941ed45a3807a069a06ac161080100ae06a802a88a71b942fb442788a603a20ccc8f911dd035622d895e8057066406a89651292136426f848b090a123c015441f90421c920f2c95f038a26440e341e38b46048c46040e78b22026e3ee87c2805700ac0c5895e8057039c01583db1296258402a81e303ca03a202ac96512a617cc01a892c8057258420f8965013601f41ac80550d3e17cc117895f0dda05540d5802b0859107e4b2860881cf039c03e809b120d039e073818b12bd039e4b285a104c6167c11c85910b460d641ed882f029605344a583d512c225a400180e7118223e434f83ab0fbe24340d18847083d015604d807d00aa06b4051842e883f22d410a41998916123c213841f033100ae015842e92a708bc0e349518b42167c429c96904721b2c429419992a206640b0895e83330f6c0cc895f008a07124a8c94b07b610bc0aa895e81ab10a406a494f8d36168c0918938929b089c15e40d58916123c4a6896509b2137c06a818712c200d449681e303ca03a206ac081030e24c44b4853f00aa03540d581d112bd25360c3894b07b610bc0aa895e9297052c21749479026247c477493b8be608bc0e4493192c2053449849398d3e00d407049378082071a499c5f312be08bc0e881ab00fa071a498c5d511f225a2497c915035524b634c869f0351249624a822f085924760ab818707b5246e08b8061022524562f88968920f003c00989070dde0f6a488c5a1089923f647e82b30a2208ea486c5a712bd242e6588578920f05844af490191f225822ccc5990add23f60908089023123d606f806901c123c61e588ed81260d22054c1a7015206a2475c7dd0f8923a6092812712e91c1e174825d0e0d239e09c823a85db024417648e5873a0ec427e48e190c60cf246fc7fd0b3a1f0246ec7df079e0ddc3e448d792be056c0e681c491ab099c11e42b191262df44af8b6910620ac45c28b988f731ef43dc455d8fee225415c880111261572346c7f70d190e8e44a87f7074519163de864489571fdc255464f9126193a1c0c80107010dce400837286eb20041ba4671900219c2171c89305c5234e44982b0864f0ae44498326855f224c157454185722004449854119c90c06449880105720c02003c2b911262004003462f91260ae4317454391260ae42a1455b85722004449855a86830ae444988010682330a30ec2b9112618722aac893057215522a6c2b9112615345fd450991260ae4284436f91260ae41b7433d91260ae419e417d91260ae40be453791260ae429b8bd68c87224c40082b90c8519263de8648899f1ef4267464d8f7a19322b0c7bd0ac1191e3de86468d232254348468f912a1a3a1d3c7f7074d14663fb8d1d0a311fae44a8d54898f22546ab44578fd61772115c4c708ae0f1c11584e30829039e091803501cd058e0b183da919708dc16688c984ba0d2202ac1a700aa06b2463c165041523162bd8bb5177d19de33d86770479230e4b0865f04e92306072898901c522ee37086c48ee71dc43b982389173116c0b082bc916f02c408c42db994e0b6c65448b186c60da44ba48af85020a1c11b48ad92d6248c2eb45cf961a173c58542e1999a130417048ab92c613240b28204914f363c6c885011ade35da452cd8310f23612451c2b911262df428448a18fea1f2a44fc7d30f8522760b281c6913309b43258491111911a622f84690ca722d4454400b9126194c005883116f5002e171800a912b352c3ad8d4c91272cbc4b485f116611ef63de895e911b37bc18a48898b3215b423d488788b2110a442c25f08b2100243cc885110608f2435c3a5075e25d23c1c78312d11196232845b1151219e12b83590c05218e5868129161521861ce839290a71b1c281485184be0efc1a9404b80962132427c93f103223ba426c02f0bc908564b4823d0ea21b3c10a871485430a842ac83349097211c4f587269093116c221472792c2) (ReplayFast.packedGroup 6 0x15c26843c9879210520abc15702960f6a506c96b0ed625e2505c8e1192528266eb84cb1bb115ee5ed857a83b308bc2f941d783ae076407441eb83da07aa503c6630436258a502c18512bd23164b18bcd17b223124d1c96910e6177a319c63307010d461a889a306a5280621782eb067127fe5f0821717c527f603f83ab11810dbe4e18af710c60dba4fcc2390cd217da2cac4c30b4d09a64e182690b29270e56580b3159923565e08bd513851ebe3f58c9e8b9f1dd42fb433d846e02441a4431392d222d42ef42dd86260d4a134c33d02fa173c57b40d58dde097c06a412f825e0b74134436786ce1ebc46a49d982462762476c4c911d923c612f84c911e127de1ae80890c2527d6049834a93e70ca45f58bfe8a2b329c28a8ca893e302cc3ef837d0f850316062823a939f0bac4f6434b8692273c1a549ed885e219c1a78089047507862c981e089572684255889310020ae42be8d1486532684194438593420e121c0c9a107010cfe4d0833e8cdb268433642bf93420afa180c9a10601001e4d08006868326841a042b387860b9c0498613056610ba4f5c23b085e279612483348b0f161c3ee87ca93c71324045834c91ab235411d420d93c619dc32e820c93c708f433b865f041917961a7834d079e09843a140a3814602840d640bb817601242f24837866e0ccc124883693c3129c254899093bf097c29880a7080109be254826e93b300d435d49d7932607d40f6823c93ab059420649d386a601941a449d1897a132c2ec49cd87320b9c1c9443392d61dac21949cb92d6250c3bb85d690472fbc2bd858d1045272647c8960938f106c20e823a938b19dc4b0475f994e1d7c65449c397da2ed43164953883a254a4e0c7d309f926fe4a185a105ad254e20d8952937b029c20549b792f61f024d8c943128d241e4a18906935f05944b649ad901e23340c449ab927e15424d4c59f0569269e2318188934b024c1e18348934330341108c0a855f0abc5be8b84933b32fc1778cbc88ef258447c85d48587162c16143a18a1611dc2ec439787260e841cb8974933704b40988334933304e409b8334876f1f4c3ef8933026a0cba05ac237016a0eda128c251047d037603f80dd00e20cd20c4c4bf087d012e0c4804a932f0eac01e8574801b0214006499392d213b450285e08b37165c2cd82389323074c0e78974931f0f0c159498d96d218945cc8b9b10622dec30d41c384e2070a493c92700111bf649088f9109d07860f0823c8cb3258c49087810f5a18022c4ccff1a021624670863a87d31dcc48f41df9b1615820ecc1d903be10ba151c4bd07d20a8a32ac6590caa2f845f18bd9179a26f45e5469192d223e4281468f8fa61dac3e5445d8022005c1668259077e0d22213c45d084d15fe16683c30a2215fa28cc4c30df9131e28c84c686e71464347432986520dca171c2e317390abe1578b9e898f131c348498b898e35a230ac4ab19f634521c2c3a310020ae4449861486eb0dd440083851921261e1ba8c8c8fd70dd464544ab89561faa1d3cd19074d247e0b9891e9273048c04280e4923b1a6c49c48b982962472025c0af0095212e0c588b88ef7212c4b046af8d5e2592360c77b0d811ba62a786d48acf0a2437442ad897e159a006c00d05592136024884c930b0a0c1ef87068b331de42cc45158eaa14543af88d4883f1df420f43259b06361420983248eb30f843ac45658a8e159423d47678ece25924c1c5630a8e1b522b5c7690ad5189632786249303021c08c497f84c608da4bcc8fb0a8925be491854492af08fc11b47898da624243c449559a2e0e9a4a5c54f0c0d25261e28392926f04644c8811a8d1b1a34347484d815e0604426488d9ab625a43558d910c9a09b444684910c9615846c58d8d0a0235bc35448a78fd6344c255487d90fa3612103c20712c519264b48d5b1ac635f4353864904da2234248864b114e191a481c9030bb9247e286890d8d9217da470cca7139a32a2328c65107451b6e3fa86da8d2f259435686970be523664a48964913f21144544821835e263c0d646e58b16152c30346e392c62f2c2c6869f97aa2faa2cacae311c114ee29d895e8137165404d466f8f9227c43e0466b880204cc20446698eea1de411c46078ef215c423d45f181ee1aea2c0c125024e103c1ea457b97e215ec5e58bd48aa31dac44f44a587be1c0a20cc66b0cde08f2192c41912e9070e3eb87c281b72f8433b8be281b3023c2f34085815a02bc11b407d898e359a02ac25f0c0500de34c869f030e168a015c551005625944a4847d09161214247848d01b200dc06d808500fa12944b485f10296258447c8503108a070c4af876b12ba1ddc4b08603025a08ec376845b00a9070e4b088f912ca070c47c841b12be256c48385a6838708ec001803512be1bb449681a310f21c4c4ad414d8d3a22fc2ee40db8916123c3ac895e806f036427289651292238c46c848d090a122c23e802b006e123c3e189330102258406d808500fa25a42f888130baa243434f82d710ce08ec1ea80350d761f041e7834f01fa24da06dc48b091e25e206cc9650b3e098c2d08239091a121423e802b12de2444371882112d10306243895c806f154401584e512ca252423e848b090a123c24680c10916123c01b89570dc903064b489650b2203044aa895f0fba13d4252895704c6)))) (q (q (ReplayFast.packedGroup 6 0x1f4c450453591d214d44ba424d849a08fa544c94514b50a1e1ea811680670a1c0194a8783ce07a44574a85830205fc11b454d8a9a0e02019c181006523565fb83288417080c031820a8c632fac318415182a22352541c969116a1b4c2814a818fea1f6253cc18f04711866349861889af135c3154a5f976a153251dc93f145f1f4c3e444f1927e1fe4278449180fa358c6bd8d771b1e362c323849093a720444b4416992ca05a44b58a6112d126ce4ec842e82d305a44b4498d835a26240d542b1856228aa3d5c98d145518e66598a2e82d325945308a5f05fa2a0425e863912ca298452f82fd150212f43d589b3101e22d451e881b14761b4c4b0890905fa12f40b484db140a0ad44af854f0dd2260c22a8463012a274c54283f093671eb440788b5147a206c369896112120ad44af854f0dd2260c2318095150a2a1a3d5c961101e258c5398a5c8c730f0c4d984a30c72024c19086128c731eac4a2880f116a28f440d86389367203c45a896105fa02c41e18a3d103612f446c82b512be153c23189b3150618e411385b3118629e231cc63912c52a1e1f883210bc92a162f685d303da17ea4e9c95f0fee179413084050692053c09c83cf076a274c39e870900a213423d5c80f116a258453082fd150212f43d58963101e29cc52e47ab878628f440d8a8309460bf415a86810f56025419086129507203c45a82fd01620f0c51e881b02d2136c15a868112be1eac22a80950c2624dc09280e894bb22d43078a5c9503203c3ad8969116a28f253fc5850d62293a536c3d514d918e63068961056a25ec2a7860b0be618e413a45b3897a0bf44d2825d0786024c2ca81e703d216dc2d988ca94bf25944a2880f14be25a2536c081118105465368bea828b05440a289748603257c5be8831060129f612b8602875b097c1d64a7b927e16a640c86528923133c322826d0b520d1c2488314860b0f2c182458b922a17820b8c1710b151f363e687f10f9129e604989a300a20d2447e826104ce0fc439f4a77824607440334a758b2229c2539c56d0dd11b1636282b49407280c2f94a71949e280a537c0f3046d29b62c68bcc81b301ec06c48298e8a24244b44745835e2454281421797c22f8c10b88288a3f1d1428f4a6b8df607a404f4a698126089c4b94a6780b6037a45dc1cf11750b7e02882de8f7b329c654875f0f7929964af8b7d1062150a522cb6912be2df44188a44921728bc4854a639936292252ac75b14a929864a0880f1032194a4e9c6ed13220ed44e94a5f916a296c2cf85a114bb143451e4a5b8fa61f0a51fc3c3147d296617380e90c25295e17380e906a52956329896887eb0f0c1fa4a5398060cfa528cd83138e3612527c69b0be50fd625e83f5060a1bba464c4bd046e0bd44644a4d973228aa19ec2cd06790c161828a3e9497153c4444a49996228ba4d5c0b31355291e3e9897b0f85291630d84d694870f3c1c184fc948300fc01e870c8b17162c0e14a3f811e0d2251eca03115128ee3f18a0290eb057c2d345e98bea21d42f6865d0bd128e626b8bc086d7135c31642fb85ce10bc17d436799ea33dc1b583668f6316a424843678f620d9a51bc6d306250bee1a9834f04a60bea194cbff0651239e1a989d311cd28d604985b2946712bc0a783528fc7204432943ad93a60eb22aac555070102e605c808f022518663f186188e1f14743874a319022233450186529413116c4af44a59b0628a46c24303860612924f4ccd719d2130467f49c3928a16743fe89a0917708740d44827811224da2b3c049015e159a3cec827117514d611281168a2f14d44b443fd8a2e0ff229ac9090f3914a629a8528811b023411b4031811e08da016c0310059268e049897293431f4c3e548558bda215231bc6350c6d267649f8432914725ac47d84f2912b2f845038be291270bf41cf875c87a70bf41e946c992ca182235fc6c910361afa446c6c90d7d077e349807d03bd20a6503823a8c97133c2d4864a900f201c004480189f61f2a0efcd7b1ac6363c6bb81df11311b464b486d11345001e00386368fef1cfc4f487428f7b1d5411e464b84da1244414408d85ea02322bec64b092112ae504888c874726745d289c309550e164ce89c3174a0e1215cc99d13862e944d083a310020ae4449857d1a1d192650486488f732e944e188a28c3328243dc455d974a270c4ce89a10ab915264ce8ba5138626843de8893112a1fdc40082b90c32152231bc99d0c6d19fe4ce867e89632674258432793860c9a2a0c99d13862e944d08540800f270c5d280068c5f270c5d2862e8a87270c5d285428ab726745d289c31342156a30ec9c30c3915564e18ba50aa915364e18ba50a9914264e18ba50a1105f64e1817c89af2e9426b4537974a270c29b400b974a002c5d88bc88c8726745d289c31342190a136ca0904d912465048490945f26746634a2d974a2eba515cba5175920164ce8cc88a37201429687e687fb146c1fe84708f5b25ac25189bb09350d0632e87ac81771f5c4a285910f8500ce01980ba86032e944ce89c3060218dc50583409133282432688989453271c1328878944f23e44b04a25899226ba511c5eb0d2128863fe87c4898b2e944e1861d1062135a259c4b3098a2642318c6310651287e3fe89c0943715b424b4a1792d623e42794a158272034411d4a138076) (q (ReplayFast.packedGroup 6 0xc4412180ed090e25941238ad312d223e44b288131292109c50f8312884f257c0c182d712c6024c1a583cf0926169c1038227047614e401a842701ae15d2569c96d12bd251e3bb89468c3f187c4c9496d83061bb44b6840508b6056c11d8045124a160401a857500ce08740a080e8924b259434d8924943f21c447c8965143e1ab439a87c5029a13ea356c9650d2a1ab42f94a1f8d66108a123c96911f200042d0897b0d9617ac123482d92be060c22f80468a6b180c499845089db25a42d0897b0b3e1b2c2f584ec83d710144af413d891a04f407681eb090a0c7430141eb92ca1394569413d89ca1dac000848d090a123c4b284d909be277446c896111f61f4c5698a1f148e1f0c52180b3105a07ac181825d006a048c218840b0c0628cc4af81d1008a019c09e81410a6920b6416890712be2bfe4b18093044e169c47e41eb891a12144ee830304ba10c4200840b014e239a0d1c1a303d608f2570cae112d52bf6110869b132d2bee45a870c80db01b402f834e92fb01c4030834e866325f4198430d80e625f41864acd8c9e257c5be8b851599208e5df88c517b6208a57cc01f00320224217834e95eb1fd4373873a861b01cc035833085bb0c3416e42e985d209743014af386ba022409080aa91db13241aa42cd859a23b251bca3712d12bc6044861300e20452512c8e708090546134864f170a29345e0853702a225821efc25d07be2892577c25d11d9191e6c7857d8c8e15f2576c39d124d209e4af81c70cd61bb23a2c1d1006a1d122a6c121104d06e65e6854c822f06e408b4aeb95ee218c30e48999286291a333c6670cc9193663e8aa68afb193444c857d11b20cea52ac3dd14a91b863708724927f25ac226893f09e5170604a85c102252ba606880a70409169e4b181590b4d1bae17386ea89e31f743bb84f095cf0d3c1e7873a808f074402384e895cb258447c85fa9207359425547d58faa240a54ccd6f1aca35dc6c8864d067615f42b08a991b192b8625f827e85ff258c0b282fe95a71d845494ad1845e2b4a504c76b141120fe568883e95bf08b420a42c984aa0b241634add83061e8e37681ca83db07b44f787a2886725ac4a1843293ab132412f89d495b7248c27b822712c525be4b7896a92b705944ad4ad9826e04b4201497992f225aa56bc15b07a92b5611384409297167c4a54ac18ff216743e0418d831a2b02569c16705792b4620884170a692b3e4b1822704052b364188a4c93bf12f44ef4acb8b4225ec13885f69587013c1138ac2881b12b40ad8417081921f643e8d82959325143e54ac7897225d22c5ccd71ab627a467488a71a0a25541b9858a910b12f44424ac5891221b21e4c4b90791080e4b184bf02ca080a463c963097e231a34fcbbf0d3e0ca2143c449057506fe0df828681ab12f406a4ac38796268a248cce113d21af445383a709212b060c5823695232ed45df8a9112c12afe2ce8a209303151450e84f28ebf04844c046758162089c04983c311f91066649867d0cea329c654875f193e1d543f58419157b2fac19f49d3908a274c51e4abb82fa09a457b8a4b15c52a363f58a8c957322d451e4ab78b0a22320b4c96502d22ad63b4876d05692ace4748975044a047a38dc71b12c5255e13c895687f71ab4300416982d225a20dbc3fb12c5045e0db8116941b25ac4a18a0c86df2b8c1b74ab1996a19fa557c6330b1a2582555c9610c5e2aaa556c01900fe2802555c58d0c652aa6369870c8e2f1b4c38b4aa7992615e431b4aa5850a224a551c5a507e11b8e5df86e2954329446c745698ad2125a08dc08902350fce1f989068ea70bf41e1895887f71ff4358871f07f513562ce84d487f70fc43a9852d07f5252645e886f0bbd249e05889488f4f261c64f407583d201d2137c21f04dd02361f5808c8f431e843d347ff927a1ffc49349ef93de125a504c8f71529256626189588a0717ac2814169941205a254fc96310eb130c0f38874952318ac0a84727908e1c9c110837b810215d2056c0ad15210cee19d837a953b24bc2ea49db8dc60ca224dc9db09351d8e40d8762953705f430d4a8d993e191665a8a2c8c6b0bf431a416982d225144b2416982d2203c4b28a8d14b918e61a085fa8c6b12f424c4315949218e43af863501b618ca136cd651aee364432384cf04da0c543d886451b1a2a666ad86a88abf31f42af4a9785d603a41a74a959026241a549c7f513812a46047811a92af21344ab4a8f812624da403c929100d157e2af857914912a362cf8a8a94ff258c019823707b307a41ec476f92521dba35fc6bf05690f664b1822707b1254e6c189531b0920de491884e900b262c324466d875620da06ac013001e0352006c013002a00321f4c16f02ea0fa20b8c16d02e10dd63368374857f0afc1ba46718cda19c21a3c2bf0ce109b61368346867709b419d467f900a19fa53ac80519b528b64028cd885c70b8c51642af855e28b219fcc05067d28ae5cd8a2a93631ddc4d845b38b66258a538ca7512c917964b385e4949f293c4b2488d94e225923b1c763111916562ca8962923f05bc48f41e38b22078a525ca7f12c9280e3b68a4a9173280c4b2402d815e00b20ecc0b303b1212e1f088b8902f212c4af47718ee2205a50ac0731429162e03e864882c7162c0b14a5f806a048c0e8804500cd0e0652f83809517) (ReplayFast.packedGroup 6 0x7e41a7877712d223e4419415f92be060c0e6895f08b60792032c969071e257c302818b02be098c4a183790c9625ec03287770fea1f2c3ee896103d613241f1875908b6212c33580f1104e08ec376870b09d200ec48e40f180fe037c46081c701e213a204cc8f912c101964b0838706fe0a3c30283790d320f844af814900ca1eec04c406592be057c0c5837b11f2257c0c5815f1286285c1f68595120e01921bdc75b1026019204cc8f912be062c0af891501320194409899310e60dec40988f904c2216428c83f686f7233448a88f90e861cec3a68051041a068c0e48ae504421a6c0cb837a80cb257c264845b104e022c032834e8d33089c4af46598c1e1722325c6b9083d18161c786cd05d9175621783508b9b024c4c745c992d60cac40c893e8b4f206450b45138996144a29fc9650c1103160e3804101890d162b085490c950d0e1a18345040906ce0d98a788a6b01ac02f82048a4b23e42ec44ed9af61a92242cd631afa12aa228c45112c106561e2804f1235037e0cb819501bd101e4cc899b080d11de1f8870f0f51114e4f3871088a3154c2c9443b956e2592032c07300ca083a020c1c700820af2218c59d0ffa02f2213cad1038326d40e0442586ba0cca094c1290b91108e4b589430eee25bc50c88ac80f701ec03a43f38d6223443ff43a58dde0d7e12a89a686731304681432b8a1623e43d64323879e0f0c3e2431b937a100218bc0e313360f52188cd6f131635ec48142d78d8e114a139c2610dce0d32120c127077604620a8c441038e010406741358482094206cc151065102961e787f5069d02863498490810b02042ea4077810a08dc02480ea801b00344b0406792be08ec37680a503c900ae4af818308b6219c29c830c801b257c015896911f21094422800d00ce12342478965109a029c1318759014224544a8402b801a0364246848512be060c22d802b02460484186813504e500ae247896509ca0b5c2ce895f0f3616440598067091a11f401580770a9a0f3c18883cf0ed62702188c35d00fe2bcc199866311ca236c4888263046e00bc35d822112d217ac290402b891e019c015831112be10f4426431181da08da186c95f0dda08ec0ad81e486070594113820e85af139446c82d712be060c0068067091a11f4242848f12ca139446c830313ee0d7403f83cf12661f12181c02b01da219c05382370dda009449642d786061f7c46c85f3001a123423e84850fa6257c0c1845b045e14e429d886701460b5c11d430392ca1f0c3be877f05690b5e03f833285971bb40e3414f91be1834307844c81430284246847d090a123c27288d901da053c11b834f00560f3c03f87c5017a1f7c1994273825a180a0f1c06b0619003606c84e512ca23642478067137e257c0f18487030600344b4423f839a1bb41ea815580fe2302006c59f12be1ddc0aa86c115b600344bd804912fd078e3fa87770f8106b637a866c810707340414159889a1bf2041c159038d01de041807682ab23e436588ee8143022404780a08237048408d400d811e00320a7c48f01da0d74050413d84c21b7c1a540d980ce1234242848f12ca13944ee88d912be060c06c876b11f604f43e987c30b4202cc2ce859f109a2a4c5218aff0a9a0fcc0158141046e116c04781e5126e144456b4141839a07440a786ec827b236427280d90ed6259446f87cd0862109447d895f0306019c2468485091e136426f89dd01da05543ef831707560e9447289f111ba11443fd8aff0a9a0d3c4ac802b012a08dc0128027027a07340e889ec827b07942168167045e125c195844f107e27b409e800312d20504292415589ca23644b280d90ed6173446f895f091a11f42428155039a0744500807f0dda2a4c43341558862257c0c1847d03ca06b40158155155906b624780ed0862109447d84e50ed6257c0c18067091a11f4242896509b2137c4ee88d9010a08dc012802709d21f4c2a88963148604f404081e31182280419c813f107e28244b4414f84ae28920a0c8bd117e198209ec27312d103b6047800c81b310f44af8067091a11f4247895d06ba00ac053c085109a036411b40a1805608da033c0ed060602844ee84df09b2121423e848d027a03b4079843108762574200840b014e257c0a7842f06ae075c01a80450b02019c0a08975044a14f2051c22f0a79028646c84e509be1364242847d091a04f44b080ed12ca08fc0798425086210ec4af80a1079e1fd41a48353012a024c0eb896303ca24840b38577045e14f2050c95f000225741ac835d03ae0c4447188db0146257c0eb835f06b225ec0f281670c0a2634050842f07aa1a1400180350a72011411380670cb21d3c36e82cb12d1028e3e287df0fb61f3c197808112d209cc4c48035047606b42ea86990d2a028c4c982d7038d0c464ae895f03ae23943e0832f12f60204302898d122a1a0423b8968847f277424680ed047d0b5e244822f084506b648a85ef035909ce49685d50a7e24ba123c22f0de508fe12e823e83d723e44a340ed92c2123423e8485091e139426c84df13ba2364123896112d223e4076848712ca0004246848509ca277446c808106360c8c03f860313621fd44df82d709f208e4276827303d6253c4e3424792d223e412180ed12ca14d4188835d048e1dfc2cf84f905ae0f3c1a4809312c62a544b6895e848f))) (q (ReplayFast.packedGroup 6 0xbac43343e185d613ca1d7c96104ea0ff448288bf08ad019e47c8066871f0e740aa4387808a03aa14bc29710990dfe28588db09450dee22483ef03f10de64b0855311850a3614682ba8687142c4c9433d8e9a200a18ac7d315510bfe502880f008d0be6228823c840f018410342e394920c543aa8ca685b30fc438985f510d90b362608cfe85830a3c14842b392d6126c24f42a98f8219bc3e480b30fbe055214ac4c30126089c288811512fa08ea149c591127a1fec475429185e62bb20aac3d502aa08ea145c95f08b62272143c4530e2909be2578ac6849725ac3b988a2846b151c2b1847a8403079c0f4828c83f3060c42441f38be6257c117804f030a0af20f7c3c3139907b61718b8f055e234c5b489b91721077601f82d883b71dec39340d98a1203620cbc2b512c9062e3bb883682c705b415a415f846a199a0a7cad512bd011e023895e8107020c4af41439282053a09ec8150dc104e60ed81ec8227118c4ea41058ec22a2a079c27d050d03c622489d2813f0ebc13740998d6a1ffa03dc63512d501ae4b5849d0931019e4b585d9142213ca032c2f900f5015e03f8af2809b258c4f78600809708bc2e0403b85220132014c2930095009e35b8806804b183c15a860d04e22432009c0130076257c1bf8387071e00940af8a8f146a024c113802912ca13244b48a7b103228c4502880f02ca0bfc18181e500de019c0678511004e248c4e54029804a257c1c7837f012628d4009803b071a0e1c4b584c312d212644b280278eb6257c1138ab9101e18343078a050a761bbc1f38303049e179c03582b50afe19a43db4025807600944b48a3112c9009601289650c2100962648013071a0e1c1c78025004e019401280270076257c4b2816509920dfc307802912d2298420f82610802107c130882f0efa00040ba84c90f6e0cf41f38099127d00a6009838f05da257c3fe8025058200ec4b28051004e183c0b284c90c1a0ad42268969116a298440c8029046e026449f86ef0eae11ac0b189610e9a015a032c96b09321bbc1764057930621e2014c0f3020a1002012c38d0026259401d894506fe0e1c01480250552019402b803f12d216a445a81ef083d015e307803b071a004c4b2838706fe00a4012806500ae29844b4405792be0e341c3837f002600a4012806512ca015c0b281c5032e25a430682b5049e272449f86ef03121bc45374057903225a2014c38706fe0e34009805700ca00a440c896880530e34009895f071e25941c3837f0076015c032816509920de404f803b071a004c1c78965070e0dfc02b806506f200a4089895f0b3a251437a816509920af411780f104ae1bb4045834f09e21bcc47a40f1928a0d444768777012225a4377890109e5027e01481d10dea044c0678401011603cc1a784f101e20bb4378823680cb257c4b2894502ca13244b58499093e1d6c52a86ef12d2203c1278091038a0af40e68229056a1b1c254813d0b9e174202bc38d00260e3c4b2803b06f20e1c125805700e2183202bc24b12ca015c1258965128a019404f87fd0b3a25144af81650992044c15e870b0c1a088422681d10dea161c47a86ed019e2b642408336813f13a4530896880cb257c0b284c90932295440782270579015e4b589450c1a11344b48819144e13ca014c4e914c225a2009c03b12be0dfc1bc838d070e0e3c0098029004a009c51a805712ca28c44b44057899225944a2859d00ae257c51a89650b3a25140b2813912ca16744a2895f02ca258437a809f057a203c0328a7b12d101964af89450ffa203c2308a550f5a12a42538065039e074c2648a590116050209cc96b02260af437a809f12c1015e27484d1101e118422a822f03ee088c3858767044206a44b4889f0b5229743ad896b0f5a2584254830f0b322a5a009c03b06fe0de41c68387071e004c14580f3020a015c009803b12be03cc082805314f625a202bc96500ae28c44b4405792be25ac261896512c2015c3fe87ad00a6005c3f4818902860194166411394c225a204fc1f70e1623b4110869b04ae23d4376407184e2270a032c95f08aa11844a2896b12d212a452e87790b32161c04088e91181015e029815f151e024c11389a502260d543fa805100e21d5c39d8af50e9a1e3c3f481650272285411d89690686099c52e844b0b3e1592029c80f119a132421f4013870e0e34009805b046e027c0f3826312ca258432c8968802725941c3838d00a625841bf837900ae004c12781e900ca0aac4a2860d056a113449f85d703ba0fe424385f704c21e6419e406592ca183a02bc96512c208dc04f860f03ce098c1c683870b9225a2029ca6b12d500ee4b28297052a0e341c3805312be059401d405392d60f7437d403b92c2250c4af8379071e01940af859d0306062c385891d00ae014c01d892d084213a20c5c95f00ca060c21a804082bf089c2e6406580ca25843c3837f071e057c15984c912861674147806512be0e1c1bf878712c2057c357818b085e060c4b488f903f208040f9829700ca25844b48387071a0dfc3c3815f0316081404886cd013e098c32c42b3856623e44b442b392be024c49b82270306250c1bd82270eee0aca1bdc98109e615143ad84cd08b60acc413892300de22aa0fcc7fd12860d541a782610eee13542a287cf0fb613dc23780510e961d020c5c42f03ee) (q (ReplayFast.packedGroup 6 0x8dc1ff82bc8dc31fd43bc87c089d725942ce84ea8db3116c56e46cf97aa2af2361c16508d51b063b58a2e8d2301745334425928a10920bec17d14562df454d41878c5a193c32a85c10d210216042896081f7061c07d45238cbe148a35cccb714591ade65b8a748cff32dc33f46a5996a29d2308c9870c2119be4c38ca08ccb1fac308433f8fd63282194cbed067d07b65f68328801707b400542af855e2f0a327c2af178918b6157800a8c4b1ee431645c98f722f02134c2690c4913ce134864e82fb05f431243b98b9208e20a8c83b077104ce0998962818b03144af40918122054200ac01509e50c2e185896a82bb258c574815c882b0f3420a42ad84f60ab22fbc5f712c9175e17385d68087245402145258a4a25aa2bbc5910aed0536482814c8b4f169c4b543538c1225920bcc35312bd058e0b78162827304e44b1417782ee05e2262c7f90cd21f2a15fcbf704d2193c1578acd0cca0afc52984c50cdd1a8e3348ac0884b109422c469f89ca2a92262cb7d12be2bdc43184c48cf31a7c4b2894108b1169e4a085a688b32df40f682b10cca2fdc15f8a530cf21164337469f8c12259234cc3c314d11a4652982be8cf32f14462467382fa193a337cbc5178215ea333c3dd03f117064b18bcb0b1a1702332c00b178a1952193caf710c60c9a21dc6b1087513ce37787028373150c0dc43b19926326c48540e38762038a213c95f045e059c21343d1845a0f4427941b9955e06e225cc969116a1a4220ac22d0972138420a42bd80920af20afc6b302bd162631f85888baf0e742eb44bb808a12ea330c2fd0ce9196623884fb0e850dc64d6895e8383257c231816506e2089c02781c08c57338417042cd999a18fc16645478a8e1cea155c96b055618aa325c9630d621c7a1fdc95f1322060c0f242ad873e249a114c22905590dc64af804f08c6178a12dc25b134d0ace47c82b282bf258c0af83fb08e10db61b8836d1321110e14284e508850d4e0c18023003e006c22d830c865f0f74442414592d610cc50e8a0c82330f0c08c413f865e0cd409f814484af10bc11d825706a505e60bc89c48c8f25ac3b289788c73070415e418d80fa063208fc045023d18d645a86c70e1918ae4ce896a8c3705bc0b682b486171bdc18544ef8cc217543b744678fba13ba1e4c3cf0ffa25ca1e0cbb50a850ab623383c88023005c008896b07ca0f020c4ca2312d104ce4af82ad031204cc0624617879e237433788c08c2319cc33c8a0b193d181640682908beb12f44e745d9976a208a284c50912be06122e3c2690c35142628489608aff251451045098bb209a4571817d15ee18144b189650b0a1a6c2bf88b9045e257c02785088aff17641348ae30c0a259434d817d15ee16142bf85c68a13059428445c79172171c2e282b1067a1cf42fa874701b518162ec826915c605f457b89650d6210ea2ecc7ab148a17622f3c4bd05fa207a069c0d301d5139e26d84e112e9057e3a5874902be139c33245238cba148c2f3460185fa26922fbc591149d15fe2fb896312c212fc407857f12be0ac40b282270bea225446688268bef259415885d9148a05f457b826915c61614358888d12c1179e38788428bc7257c0b2894c8aff178c15889650bb229140be8af704d22b8c4af884d128a1f742c287fd0afe004c2f389608beb2f345da8bf70d3d178e1f285e28bcf292c4b145e385620d6646a86f706b1177e13889c08bbb2fdc52944af895e25a22ecca9117ee0ca22ebc0130eb9175635986608b9f08ec2178257066e04dc202449199c2333466a8cef06720dcc17083a700fa1a8424841298252038a042c91d010a23021e9c96b09ca1bdc1e945cd92ca1ac445c40d588c603522e4c6d90d8627e21bfc96b06fe1dea2e0cbd917dd165643d887f12ed0ee64b086cf107a18e2039cc930af2298a031c06300e60d3a1a8c3b906ae0d42079c3eb01e5161e17385d48b03121c3d2457f928a1f122bbc94511d5158e39a87c4886b10d44b5455392d612f403541a5922a0692062c96302ca0104463820300c6031201cc03903a206a2284c50912bd151e0c987428a631a6c1bc451992be0584284c46305790936121824c89e7119c20a44f1928622cc35187e111e61772266c051101e0af2257c5df13f6178a250c7c5141e1f0a033c06712d50bee1df82fa8743132c1d04331885e0cc204dc7dd0166251404d8a0f0f89010e0218617034d12762a585988937251421843ed87ba0fb224cc955114e12062638804882f1604208841711d110964b28608881301fc21241ad835a06a2018c22f12be011450988170062160a07dc8170a7a03ec080861282bb057420442e3993629241718ca888df2ed44b08bd50c562f3422ccabb1489108644a8420831b35ec350864682a3257c0b2845b07be022c0c6815087f3257c37a83f888af02c405987c088a708ec12b8969081623dc40c89c7146d112e22c83dd0a610d56175842f06a9014e4af825d00a510fe1388a46886b12f4250419f8c02067c2bb44218b1a036c4b1800313fe08ea1fec945158106de4b181b70d621e021fcc95f038e26540e4406180c201bc102435992c22ed4371415384721b7c4fc40679032019a0a3c12113f9035e06b814702a625d21a6c25706b20d32062c0c502b608ea1f6c44907d90fde41d880a87db09f444343e3897a) (ReplayFast.packedGroup 6 0x16441918185045e014422480d3006602e4272828507d62122069c591151205c43b482b4818f0bbc3e587c712860bf44b540c3928a1f5c2c887cb0ed20ad204dc22f011225ca03cc81707dd010e02182eb05de169c4b440438086031c1cc837d06ee01e406189b50fda08bc028809b12d2251445a80d30d6212744b18a5d02ca1332069c591045e20ac025896305e2148c37287910e16203c52e40c38086031c1cd839506ee030c03c40c780f207340e880430fda1644063896b128a23ac25083cf0be9026e4da822f00a211044b186b10135031e02187ed0b22250c27a8467032d030e0e681d1096627b204dc0c701a501e6028822f140a1342021c945008501a64b584bd07ba128a021c0c302f6010c4b5896902a5017e4b588130a49010e0618191045e1a6c028805f00d225a403c850b00861ac4228877b047a0014376812b08c22782021c69b008625a402f880f0fba08bc028896308b62974329854b07ee09dc1d782930d6a1baa03cc69b0b2201a44b4805f0dea203c3ee80c30322102419983370dda02040028243025a01e41a0827480f3258c26181370f8a1394009816e80d30614117805109a1017e0c2804301860644117869b00a218e4216896900d21a6c1178051030a10b44b480c30322017c28580790dda001404d822f00a20614220406981ae142c03486ed000a059404d40d7916a1bd419b8409090e1bb414387230259026e4b1877b05f101e602f822f00a20614216806880bf1a6c1178051030a10b44b486f501860644199808108121bb4002805f045e0144220405f92c60d0413a4043822a151404d81b500f207340e880c3032208bc34d896900be142c0f18591045e1a6c02880430d6204ac23089e08087099428581b5101e1bd44da81d3032205ec117805112c6130c04582050436148413a81b10bda152c2d5823d0a1a0ee44548295069e211402185c302d6035c1da87c483c71bb44f58005010217f40f0820d0cee258c23a8093040904564b589690b4e1df43bf82b48137026c4b589690b4e1df43bf82b4813708bc02886390a8a07340e880c303221a6c02f850b00d21bb44f58005010207840b2896280d312a411780510c72073c0e9816512c61ac409589e104de10541e68af91236026a02fc5450dea1644117805106660cdc12486ed03c6017c03488ab0d6204542c183c311d501e622d854500f226d40e681d1088504ae044812b07760452221c96b089216441ee844307fe23aa066c963098614d203cc22f00a215144da896911f2030c0bd8079019a13dc26581cd03a216444f683cf078623aa03cc54512d223e4028800d136a07340e8822f102e116c22083dd12c60dec0c583e3061a17d403c83bb079a1e3a2a2c22f00a2134450242a18a5e11320a9c60d0f7503364b585250a8a1dfc36540c38d36030c2dc80cd0dea1eac19a40cd845e01440c284d0818708bc0288153018603342e280ea82a716ec0e681d102a60a822ddc22f00a2061426842a193d6281c02b4295839a07443d4829482a716ec117805112d2063c30681850d36134437a82a1090e09d42a5850d02a51ee60c284d08b771ee42dd86f50f560a822ddc185045e014426845b98fba16441178051010216e406180cd0b7603aa3dcc18f0c1a25a43e48969030a1a6c13a8081045e014426881d1039a27ac19884a9094e17143dc47c992d61eee22685a68f732bc41e683bb13211eae3ee848715f625a23d4c3cd0f330eec4f0478f93c20cc2150c69b12ba0a8428585fc823b012c4464087810e048408e4787897a1bbc20544bb8fbe0e743e44299816602f405841a592c2242413a8299034a17ea23bc7dd116a11da00ec01d00360f5405884ba8f0300d44af81d1035e06123bbc95f030a13423b7c76b11dd1d9e5ea81ec831b35bc3528ced09821a1c681868d12aa0632256c4b7095a25d2375c3c3134518fe6708093134633b41e483c30d161af468585df0c5612622ffc2e10931144631f82cd1a0a0e9c1b9818c8903341467f8615074e1202237cbf712be20c41588a3908de07b208fc42f07aa047a0ddc2370dde0f6c0dd846a826f0f3c3fa80930a2104b609b812d0ca61f8c3ad84bd0809162664483b1000e162a298c59d073a1f7c2bf42078c1e25143fa86690f82167c52e406f80de081a25ac53112c1038e04085ad01c5052634e86950969003e00786f702910bc63ee88a082eb0644388416f90ea1baa09ec96902ea05bc226813c859b162416642b38a160aca164c463009e0f141644251846e0bc412844278bf2109c2ff47658892110a3aacce113d119fe55887270cfd1d2e12f84c9079627d235cc6450d721c9e5058c9a8e3f1dac17784348e1f203c4af822702ca011431c470b8bf22b442ff438782460e1a134c26914562df42e346398c72257a0f6cbb512c227cc0f6858d179a0daa381c92d1539100e4cc899b0805069611081a48b0f142c47c849e86d320c45264253877e0074129858686cb1fcc3e787ca85f707440e682fa86c31bb453e86ed06c20d944c8436383ca0d8c1b486ec8df7258c37b8ace8de312f412f83048aeb01fc2ba46e3897a0f2c12f834a87a709741e946038c9e23121b1c95f03ca0fec1b083630dd90ffe1e787f50be90af636987d30e29071e0e3895e83af0af40eb81c7838e10b40ad8045085d0af64af82e90c06))))) (q (q (q (ReplayFast.packedGroup 6 0x4d609a823a8303251411387b9039a29a41e780bd0532167c07583d506620f8a016c1810059012e0c9804b0a5e280c286404b8326206c40e897b0eb606444a2801100a20a6c058852b0c12143417e8893097a0f0c127860b12960a04457854d150a012c04b81410de620820c9c191057208320c8c49b053606440c9829c855b251434e88b30fa90a7645a87d30e2d0a6e008858d15c613cc57b832706d2193c2ec85dd10c600f421289091062014414e839f057200cc0ed8d97176a13fc5be8aeb05fa1a6444982ad17960a0414d8c9306d60d6433e8bf70f4e0a7c3198ab114ee32241d884a519361adc343820d103a206440d8105068a14fc5b48006868b37146b78cd719de340c3aa83a7098e18646ad807c841b1b4c4a28ab9031e183439687331596083214ec29d128a063c306889b0bbe09c421f872902e61b1214ec945053a207440d8a4715690a7655c818f0c1a1ccc2ef429b9212329c14e829b03b50cde40c894511521cb439984f900490cce11085a4853b0b6c00f8ca70a2a0a742ab865f03490cc63b086be8653280c15a42cf859e29da191c2f30559072e22d818303950c1e17584bd00aa097c06a831912ad0b0e55c82b988b60a4e1ee829285671ce445442a1800e12420f6c5c7147107161fe87790569068e5e5836b16fa187206bc735029a1222069c66903d900463cd801101ae068c45a8945097a063c36981c501a622a439989c08347035c008871f13821ca4544891f1351035e2c680111a162b8c279862d058612f42bc81a31b2e22d44a281c50c1222a42328b7d16d20ac40c2872d0e66171c418864f147219542bd80d7083e13e415a40d78e72324c028883115c62df42e384c119c233346e28bb509ae2af41ba867d09621a0c06b836b0bc62f2a06bc739192613046708ccd0c621e9c3228ced1a06126431580d719122fdc31941f587c60c320d1c18305d610d422d8051027a068c2f18bca83470b0c175843516fa00441838323128615e4666858d1a1635bc0d189150bde17ac3ac8b6905720a8446f41a3860e22d417584350566063c0c1805108b6235c17584bd0346000c217897107fe151c44b41a389721b1c2f081f503461a5434e83290c1904f609e860d02da056215ccd5b19c213046498ae309e62ed41578831170a2934411862d0caa2efc5ea8abd06ea19f425886830d1a171c1b586310f4e19146768d0312aa01f46bd86a707ba2bdc43180ed0aaa2fdc1bd8c89000e0ec463e8755057215744538d650d5636346c883448653250c4bd8853089a149c3e085650ff6165411e4323897a0712183c2eb086a1cdc39884f9083e0ad217cc497089e197c4ef844b085e000c10a42c3802205d215dcbb5000d0aae2cf86e082eb25143fa818f0c1a19a43db89b680d7064c0ba40118022258c25f81c502ca01ac1ee8ab9044e0a12035c4bf038a059445a805100d6250423282270c71085643c8750838b1d6c40c806a820b25144bd810480f7242436987a50fa61d840cd87a1042900464a288b5057612f417e8587038a054c03d875b0da62a0c2f5818f073a127c183878b07ce004415587d30eba03b445782868577251402881c502a601ec17e843505862b8c2798bb5055e1704316858d1796195c260839d199a2df46cb878b07ce00446e286090c1a2da4158818f1062171c5df84d706d62af431883750c2212c41558af710c61d74076855517ee22bc3028c890abe15e463e8c93018633542ad868719de190c24042ab8d6219a43db82b50b36093c2b786f30575071605881c505550bb610482ed09a9068e4c981f503450a4e0c18764838b0e7440c88b51282119417e84bd00a20f0c3ae80ed07c62be411f829303061b340b081c485270614268830d045e276414986f285db1f3c3da848303310aae45a807b0eb60bf421a8a3d101e1e2c008805105560e7417e84bd078603b41f18af9128a2a1411f830d048e134216bc52f00e10b0e03d878b07ce0044176823700261c12123c24713b10aee11b802f061d0aae03d875b05fa10d4149c8b5147a167c3df872d0e4a0ad2143c19b0e1a0b7c29481dc850b014440786388417082c3d142778b22010c34d88b884df18ac35e84988493250c22687c28487010c2c8869b1171086e1f586cd0e09083613889a0840b01440b381c483db159411c41e389ae07b209ec13d0569019e4a08066836b1dd416b412b979a04aa0d8c831147102e605c863281af1c8c39c80d6832b113447c8a9482d705ac2c68abc82d728e40b540878162021a0c5c28f057505c64f087ac82df1bb42db819481af32a406b416b979a2f5405c832882a723e40c54145896e0f1c56f412d990e030a095ca390ecd04560b284630c71035e6498a62819b074437a83370662092406686ec818f13440e885f4818719bc35c40b9976a0daa04dc7371925010e4a28042805712f4015404380861f5c2c88051031e026c17780c705d61f0c1e7838b00960b0c155409b8086026c2e185bd0586030a04dc18500861f5c2c8822f00a20c8c06b859100861f5c2ac818f064608bc02880b912d21b4c45a80d313421e2404d878d0e6628c455c87770eb612f40a040d792d6051450684330d1e132c3cb875b0136050426840b9808616440c780b912d21b4c45a828701a61c844d040d392d224243b682710a1a140a05cc0430fae) (ReplayFast.packedGroup 6 0x2da45be85c706d62fdc2848c8719260b8c31585d701350486175842f12cd044632f8568800b183400241098812173a083c94510321134176409b9a16050c6e28498800b021c297852d013a15e40258531199a2b8c279862d002225143048b6904d2193c32a8c7d0bb219c42ee8665096214240968185190e22d402885bf000a116c2318c931936292466a8cef06721a2c4078a5508ca167435886f31b2e298452e8dc50136041c07b88c101c2020401f859911120544386862b0f6a342c24c409b89a203f435180b10135001629889450b3a1ac437988b503fe235c07c86390a72059c24b865f0cba0d043f28005007e15d418640fd89a207440e683e3018e04240aa40f98a62041c07b811113b223042fa80810cd216643db82b4810f027463e804b199a004457184f30c5a0c9c1b4864f0caa021c4b18bcd0c061774338866509622fdc113816510c62bdc63e894510622b8c028818f0c1218340c28b7d029e18e45b485090702365c5308c87025a157c6e2863f0d3205d2077c1bf048e0552075c46311ae0f8c37183cb07aa17d40638035045e03f437986ba819b0f8c075812107aa02d60ad86d881370e741798607010203341874087813a22d40c78609010e167c4d4850d0d8e01ac16f8533056e077438687110f661c743924087830a18340c7804b128a004402880870fea054c0ba866909760bcc05888a10f6e08e412786070ae202044608127013623040938125043e1bcc11784d103a608fc25683b71332266c23f840481370c3c01786ef019a134411781fb045a03d407788b90c420f5c02684a3040a12a425384551565021e04e8c7d00222b8c279832715ee0da432785d90bba012c66686090a1204b46438b6916fa061431686550ce219942588863128a20c40288ce107c613043418087073a02c434c83c3023608fc5e58bf709a22aac117855f0de627641868a51101e118c22d8a7b154e365c1a24087976a342c025809d18fa00443048509190e20c45be8b6900a206146668ae309e618b41938af706d2193c32a858d0bb219c42ee86650962063c30684c1025a33846768d03016a053c5e5886317ee2aac2af862b114e33543418955098e356c03e8d6f1af61a9c4a283010c7619441888dc5089a1f0404d8086819b2304093812503a607340d0823f062e027c0f740b59a161304670868316fa16344318af7128a20c45718d9717ee1ab406682490fb623e440c844d109e244c10480b4819b37141e084990c66157c31540b589f61f0204ec3ab007a251400880b50b3a18240c2809d08920f740fc828305121bdc4b186b10de61a4409a85a2813b004405a852f0c1a06140bd82f30b3a0eac01e89450b7e171406680b10de619a435d83b30d221b5407c80f70a1a0e4c457809d050a22d451e417b830a18344a280b50b3a14bc46f8669019b01442e286f3007a0f8c4cb807f0dda134408385f0816b012c1d5894500222b8c279805115ee0c9c1b48bb50c9e208c2ee80cd0eb6206440d817b019a226c0c980b100960bcc1918945019a207440d897b0eb60eac01e801100a2063c304818511220ad405a87f50cd2181c3e58081061e1c04460821f043a1bcc3a18127045e098426881d303de08fa0bdc96303d2079c0b2822706f6365c0c2817b039200cc53f80b1150e060411f41ef895a2664202419395c613cc1938af706d2012c5da89451b2e033440d88190eb6004432788230bba05ee6858b7d1b8a2ed44318425199a20c45718609056a2da4284824f0556184467084b1097a0bac26084a30d062fdc18381b91912030c1d88ced04dd0336025801100a203340bd81930f7e0ae44d48ab90e5a1c92066c96303d2079c0b28227050a1ee416180cd07ba0dea066c96302ca089c142894500a2063c30681d1039a0ffc4b1816507560334059823f040e0f8a066c1cd12c6089c17587c10cd20a540664193928a05ec15c82090c120044028818f0c1a061405a87f50cd21f2c35688b515721edc3ed87cf08ca233c15a84ef12ee178c2b88917084d06061228250816b02c401983ab007a0f8c0f7823f0502134411786f3108202d20bdc18f0b1a004457184f3064e2bdc1b4864f00962ed441185dd10c600f42128ccd128a014445a846502f602cc0a381810892060c1ee81f9053e29dc0ba81f48303251445a84650af2342c41880511b2e2ae4304860d05662df43968b690a1225ec0c281751926150c30887a7083e178c5fb8ce1096219146e28bcb0c66001c2608ced19120ec4343858a82f7163401e894500a20bac0bd844907ba07e414f8a7702f20ffc44b81750f8a17d438084bd085e267c2f2417b928a22d423285791a16004457184f3064e2bdc1b4864f176a208c2ee8863084a20c40288d971572182430682b316fa1ccc5b48509030a05d464987c10c22178c67087a7089a12c45e584c10c8a37142aa868717ee33b42c44135812e0dea043c4c10b1a218c6668d6f10622b8c3048b7d16d2356c2bc830100fa156c1668d7b0c2a19443538d630d521aac54c8d8d1b2237142b08153099e338419d85490f61012e0bd80110096258c04381e900a2126c00987050dde1c1c37b408792c6079c0f4805112c6089c0b287b9039a07440c08033010e0c240098a7f0dde04d20bdc8b5062a05ec0c880710c19064645a831502f61b4c3e98609050d)) (q (ReplayFast.packedGroup 6 0x33e129823a817300f40d640af815e25a451840af8c1225044b48819015e194c05c8165044e0a1205cc941010e02e44b140118ca215e400840af815e033c1ce82e7030a25044b4881911f22744036805101c2298427488d703a2037423e848b0211038605780cf073a0b9c4b4881911f201b4070848b01b903860c2805112d2298446b88b5010e258c358860f0c1a250440c88f913a214b406e847d021207443c08205122a044442989d714350376307860d127d033e307860d128225a440c80870ee6033c06e82b507d21cb432940cf810e25a4036860f0c1a033c4b1852d02ca250440c824b0916061447c8a37116a29843698745145211aa06ec5970dd216f437940cf92d2183c4a0860d10321dcc0438a7312d2194c39686c48173088427540af815e1df43bf82b4815f021c4a088de815727641868a60814f0d042134087810e1df43bf82b4813b1a2468185fe810f021c021869b0929021e04e808712d220944a08a170dfa123c3cd409d8c120274021869b092902760c28af70ce62da40be864f10c62b8c2e4857b0c5a19541b7883112d202744a08819142e123c3cd80ab014e0f0c1e58b7d0a6e05ac1ba83cf11ba1f046858c9307760f342c6848b11f2356c6b780511b2e338434089a917ee00044f986110f4e02bc19b88b4815f333426083e301da08fc258807b0d0602bc2688237044e089407a802f1796185c070805b0102087c5da88470762164c19287bd054102ae40c8941033202c405986ad08ae1f0c118858f0e6622a2053c94112d2206450b809d091e0f8c246848b11f2176c028811b0282134411780ab073a02e411086f3015e0e344d48001014d02e64ec830d14c102ae028809d128225a440c8a17091a122c47c85db02360504268848f0f3608bc05589a910321c9439685a8815f05841ed815714da24c2055c941103206643e087c30d5a17cc118869d0412120a04ec0870d36010c24a409b97c605dc5f0408792d201b203dc6450af101b6002896b0b4e1df43bf82b480d72f2c5ea89630b1a18c45da836a80cf019c4b5406392d6248402f405b8172322201bc06d00c602aa008c0070c75001601b809b08be016c00882010306079c0f489bb000a2044028809d00760c2410d86f701e60cac0c5884509d2021c0d0819d08ba01ec1ce824d0dda099406e8793090e01aa04ec945006e026c22f81830022016c0f381e9137600144088051105a13a404381cd024207ac0da81c5044e00a41e8897305ee0fac1de81708137004402d89bb006e00144088051128a1f8c0c784690c1a0bfc0c284e9039a021c04d803b0dee0efc12c8354813720444a28469010e061427481cd05fe26ec56186a30241021e0fb81fd0c7101e63ed814c80b7016c01b82c102ea258c01b83cb05d600144a2805b03061834028818f02b201a40bc83e301d617d412f84bd00aa0f54059803505ba0c7c072405d9aca35f46b28dc50955016e518800480a716742e64037806e00144a288cd0fc6060c028814e806f00946668ae309e618b45e589630b1a195c00288cd192620442808831002225143048b690a1209a432785d900a60dd430884b1006e0bcc02d8037000a0ae4518405b98fa22d43f18579027a321c0968b7d1b8a063c64d8a4919aa33bc19c868b00ba183446688110fea1b9c4958a81036a151c02d82d880bb0174296864b036e1e4c1ee851280bb218c57b8ccd15c6338431584c1074e356c2638bb500fa2fdc1d183850d42121202dc97b01a500de0128ccd00220014304850915c613cc4b1858d16d209a4029862d1796195c32785d906ea18442588945192614044188d0b013600143048945004a258c4668811007a03c401b859d0a5a1ac4325818505d61bcc0d481a703aa1bd448a85e90cda08f428586dd03e21fda01bc011000a18245da8025199a142457184f312c616345b4826900a618b45e586570c9e17641ba8611096220c4028836f06d6016c0578bf70c66322406183b119aa33bc34589450166017446680f11a161834377808700ba199c1bd8079012e00dc0ec40878c36021c33482d080b705d40a38011007a001430488cd01e20eac1f1823f1462060c2b3845b130a06ac04b805b0619026e63e81750af204f4643812d16fa33846e28c9b19da171c26086831ab62924681868d0c562554453807d1ac61a846be84ab0ca218ec5da864d06d62fdc31940878672255431588a71316131c4a2860d1b2e186c0ac8dc50c91016e11b805b127100964b18025000a183404d896300a2021a04dc2d70321021e46680f1007a15ac3048909056a0ca40c2854f0c16252c3818095016207342f34025800a183446688110936251415681910ad603c401e897b017a1ca43f887fb004a153c30581a50c8218f432d8ac480a7193c2ec85dc809718cc326401582ce044410a4005810e14bc002801112c61674306804b02ea19a43db82b5046a0bcc0f489bb116a014400987050dee1bbc00a87e90b96014c19584870f06146a025c185010e14b4008800512c605944dd88b500a20bac02583dd08b6256c44d832b09d208540e88265019d012e04e8c7d0022251404386090a12012c6668ae316d209a427980050c061774096862d0c9e19543388665096213043438ce119da258c0b28bcd116a365c04d82a30565026e2608d0310622ed457189450c12) (q (ReplayFast.packedGroup 6 0x2fdc319801105c233541d38ce9098e120431d8d5b00fa35ec353857d1b1e294407982e515ee0884029408397ee183c30682710006258c04589091ab6324c5b488d315c609a432785c10b1a2f2c4188b7d0b8e28e45ea8abd00d61e9c316865706ea184401e839d098206146b78dc512d6365c67080b110c6051c1f1805b047e2ed464d867f06d61a0c31980110d6e33b4681837301ea1a4c2be8d8f1af601f41d389e901e62bdc0298a0309aa08842868785010620a207aca5112a60ccc17240f3992615e4003408b9b2e000c418808b0c1e18344a2859103862da446982b10c9e170468589630b1a2f2c6e2842514960ac45be883116d2365c57b8a9b14722f5455e8bf7199a13044188c9319c227cc30887a700f612c467686831a06126417080110c662ed41b540cf9ade342c2608ce1199a03c46768d0312aa01f46bd8591128a1a3447583cf15f21bb426886a7008a033a078cc930f4e01ea067caa10af902be64987af199a338403d8c8719da326c681849905c229242bc408b89822da446982b10c9e17045be8969128a342c5e589630b1a18b432b8c931b8a338457185c714722f5455e8375015e2da446982b10c9e17045e589630b1a18b432b8b7d15c6171c51c8bd5157a0dd44a28d0b01160eac01e8ae309822df46ad8969128a342c6b789630b1a2f2c6498ce10936242457b88630c5e2ed40ed86310aaa18443d38c89002219fc64d86b70d0633b434686bd0b16255403e8d7b0d4e15f46c78d831b0a107416d8bf7000d022e5fb808a815f31f42bc86650f5e2ac4341809d199a19146768d0309320b845248c9b190e18c45da836a813b22d4307860d128a09c421f85df057a206c38c872481172da46668ae30b8e13046498ce113e618443d3807b096233b43418d0309320b840088633176a0daa043cced013901fe045835d12cd00761ce82e705f607440e683a10812033a001c01d0e96000a02bc27315cd007600e839d05ce000c04380af04ca022c1ae89e300fe184c13083cf0e821cec02b83f1111625a423688f90b020cd2057c00302ca25a4530801d030a0b9c05786ed03c902be26480930699007600e8142810722d44b4405791221cea00ec01d0efa1dfc15a4041844e0e1c049823b11fa03b402b821304320f34435401d8006024c113818500820b9c1e1801d01621d7c057896880830614001822702ca25044b485a714c20f8c020808307fe0aa2076c38702a903ae04984c90df60974300400380061822063c04f08c614ec06340ab8dea17cc1178185038d000e00180ab128206144b488f9103203844e88463009e0f2c4fb88670dda2492055c963015625a430681590c1d02ae4a08969103223e44e8800301560b9c42886f504be0efc1a4846301d604340e3818481d7000c4a0881911f22744173803b01ca169c3bf877d0569039612f8a3f0162013c1df846301aa10543778787101a0c6c51988e7058e0e1c16982d5044a139c1cb40ab928225a440c88f913a2356c5b488d315c609a432785c117ee294c0c3800304be35bc4188bcb12c6365c6708d0b02862bdc5be804f0796218c55580d919121844337867f01563334260834b01861a0c0448ced0d1a340c4aa807d1af61a9c072804f103225042d4860d0c1e0614397844d01d61c944bd40e59b8612642be82e11b1e157c528803d059d038617783e08157000c3b5894114b628ec2cf872b0ee20ad2047cae304d2171c51c89db12c616345e5805b0761000e4b1800312d2183430d81948007000c40c8968800725a44b1808f0005028647c893e811f23e4307860d12821644278844d0d2e0824427891309061f44400400392c6000c4b4860f0c1a050c4a0859d00f21abc08340038c12023c2608ce1000615e46668c9318fa2b8c279832715ee0da432785c112c616345e5886316d217245ea8abd0f5e19146768d030c5a195c338867d09621a0c6b78bf713b6321c64d8a4905c20e9c2638d5b01560282057c94111f2206453089d10a76095a055c07d09d9028604784c119c2000c2bc8ccd192631f457184f3064e2bdc1b4864f0b82258c2c68bcb10c62da42e48bd5157a1ebc3228ced1a06276c6438c9b14920b841d388311ade25046cb8b7d1556193431d8bb50c2a0e14050408f92d223ec4b180031282206445a876f08da23ec3e982bd0336143c0a485a48023322464d890a800725a40088963030a18241cf80b105ce250447c881913a2219c11f8033078615340558221043a087c047881911f225040018387024608bc460860d0be60204488897b0dae0782047c2e710ce0f0c18680dd08c211542328a5714b2211412e808f131a052c11b40a19aca262c6be826c802325a42608ae309e60c9c57b83690c9e17045fb8a531a1619e44318d6f1926258c2c68bcb1282365c670860916d22df4418836f01b2016c5da86110f4e0ec433f8c9b0d061adc6768d0312aa131c00884c119c22b8c279832715ee0da432785c117ee294c33c886316fa18244188b6901b2184464987a712c616345e5836f00b619fc34183b119361adc6768d031a1625542638bb511f20eac01e81db128220641048d6f1b2e1dac156876f0f9a120c34a86ad0b4a02cc3de8147000e254c6ad80a08023333417088a7131635ec353826d0021021e4a08087015e010c34d85850be5037617383c313d9) (ReplayFast.packedGroup 6 0x1bb4190831d06ae0d6c13f808d02c2025c0e580c7931a089428240af879a2b7a055c3f30ffa16744b48811128a15fc45a86ad0ac61be42574079926a01e204fc447013d01c65fb88d30c5a0abc32a834712d613942ce8d0b11b213046668dc519261ff42bc88eb0cfa2b8c25882690d06208c5df868d14a61ebc3228ced1a0625540ef88a705c201cc6438071004502764b48811112e12bc04c80d681171ac4379408791b21394218408392d220444a2856b12122a0c15a85eb0eda03d203dc9690da61f4c21488b50f3e145c52085570cbe069203ac17d14722df454d403192d2242436887130a3d00b601883fe805708bc17584bd0036028c4cf805680472ed40f1401b85d627dc015401184fa12f41d684d280071824001896b05d6006c4788010803f338403a401b800600b44b18969002210ec307860d030a118c4b5807b0036007c011830c80f7167435889450de606141e580f9018d01d635e802119d901ae67084c10d05008635287270d6d0066010801f003202c41c7402d928a00b446687e312d100b6008800312d612f4016869b05d601542318591015500b600888e116d2234c57b817d17ee061c32785c114a62f2c4b18831000637144b58d9719c22b8c1b788630362276c308801318fa321c3378ab1005a342c4b4809d16fa333455584c100f6157c043402d897a0bf401d80e480271bc425e825f08c603541e5804f04f200b416386ef05ea277c1d640118c12251403a801100d6000c4b580830876004c42680ea8107022c4b4806b02ca01d4008800312d6020c2d9408b80d601d400180110066024c4b584c305fa0f0c57786f706061d4c37a835b06ae059434d8591030a02ac49d83f508aa011418580dd0422139a03ac96914622da4469862d15c609a432786550022356c4188bf700d6324c0018dc512d6365c6708d6f0116294c1ba84c1015e31f42bc86650f5e2ac43418b7d0b8e11bc6438c9b14921adc6768d0306e6033c001806b002225ac0648074819f0b841d3807d1af61a9c2be8d8f1b06361420e841b044e024c08440c993861db43b482b4815f000c4b5806b00220bf4261822701260f0c3a980b100ca0f8c0198aef1196047c54286ef0dee055a045c8d304d2193c2bd8b7d03d901d60b282fd09861a64330822701260f0c02481cd15de22dc37b830301a202fc0dd80750192032c0c281ae802325a4518801108f22fdc5b488d30562193c4188b7d15c6171c51c857b14a6004424d84c1199a11646858003192637146cb8ce10af219f425886830116342c6ad8011093613046708ccd192625a422c8d97000637145fb8b6911a60ac4327883116fa2b8c2e38a390af6294c2bc867d09621a0c346896b07c601ac1138d6f157e1f7c23780f119da340c0838955149201f464d8d7b0d4e15f46c78d831b0a220c20e842107aa016c5e6818500a603f40818506811731f423780ae802325a45188bf716d2234c57b817d0c9e20c45be8a9b147215ec529806b044e11646ad800312d6130c6e28d9719c20044175860d0116333426083e3024218442588683019e0612008cbf716d2234c57b817d0c9e20c44b48b7d153628e42bd8a5308b2342c64980031b8a365c6708ae310c6036430887a7098215e45588683024e2fdc5b488d315ee05f4327883112d22df454d8a390af6294c22c886315c6036430884c119c2324c3d38d9700063714685857915621a0c03c896b07c601ac1138d5b07562ed40dc8c890022326c35b818d19da360c6c2887d0d7a162c441841d1102126421080ed05c2001c0598bcd023602f2093cc7d015e0272090cb6915ee2df454d846e82371ab427d4111817a16842ef410987861d4c058811e820f3384685849b0bfd03d63ce8a4681e70f3c1e48049119102ee306808a80d701ac51889688097012c4f4408b8176183c138406b8c1201aa041c3c3000625ac25e82fd15f20f8c376869b030a17dc11784d1008a0374133837908ed01ae2608bf716d2234c4b1806b01162514158864f0b82294c4188a4b15ee2df454d8a3913b6324c67080f300d6022c001896b128a0f8c4b180b114960f0c2a681850bee08bc1c3808281e733340788ced1a0613046708bf716d2234c4b18003128a0ac432785c114a610944188a4b15ee2df454d8a3913b6184466684b10d0602c41e1854d1ade16345e58dc51b2e17dc1178d5b070e0dcc52886930afa363c6bd807d074e0b840088633176a0daa041c30d02d101ae4a2806a80e32df42e3406b9b2e000c4b18bcb0b1a2da403584c119c2234c57182690c9e17044188b7d0b8e28e45ea8abd192631f43d7862d0cae0dd420c857915621a0c0388ccd0c8a33b46e28bf713e6321c64d8a4919aa33a4240863b0c9a18cc5da836a80e32fdc001806b098233845b488d315c609a432785c112c616345e5883116fa171c51c8bd5157a324c63e87af0c5a195c1ba84190af22ac4341860f0c1a37146cb89f300b6326c52486b719da15e46498ae304d2171c51c8bd513e6016c64d8a4910c631f40388af7155619345da8cd70a8233a4240406b92d2000c0458b6911a62b8c134864f0b82258c2c68bcb10622df42e38a3917aa2af4316865706ea01ac30884c11b8a365c6708083199a03c42588ced0d0613046818ccd16d22b8c2e38831176a0dac1ce8d6f192633840588863028e)))) (q (q (ReplayFast.packedGroup 6 0x6a011cccd0982154c175850903ce07a4034832b176a321c25380230006027c17583dd04be08a41468351088a1c24043402380e60b844538d631ab6342c6708bf718fa2da4469862d055e19541a38c930af219f425886830d1a1ff464380730b3a000c4b48183106225142bf857705622df4571806d1046171c3ab8a530e9a1d1c37c866f01b6007c4aa807d1afa1a9c25586510c761934319836b179a022c44d80ab0e8a0c4c514895a802f000c00a8016803700540048c7d000625ac1ee8b6911a618b45fb8ce115ee2b0c4318227012605f4649864f0af219541a3867d12d2356c00b8d0b0036000c00a801712d625a445a83dd097a25a415e874f14be1f4c0cd86d31212059422d81830106256c335878310860994186401b999a13042a98065096214240f38bb501e61a0c64388230d1a01cc52982e10f5e229c00f8d6312aa01f46be86a7128a15dc02e8ae3000a19443ab863b0e9a1d1c32680db14ca18ca00bc96b07ba12f4300829707a5005600d896b000600244b488b5002e0f7425e845b05d601a428587fd0b3a258c3588969128a10ec029889b0d5a001444b873d067a1cec3a482610132100400a840a8037356c00d84c119c2005c2bc8c7d19262fdc5b488d315ee05f432785c114a61ebc666864519da340c001896b07ba02d4643807305c20e9c03e862d1796258c2c68657068e19f4558868306e612f400482eb176a218c4b488311b8a00a4001800912d612f422d8145013e0bac1e180b10a9a0d8443081830856008c4c68123008a1bfc05686cc8053342c4538d63128a35f435384ab0ca218ec326863303462b8c073837f096a11da00dc96b05d62514004801712d6000c4b488b50fa6066c369871500f2006c6b7857917ee31f45b488d30c5a2f2c4b1858d0cae0d1c649867d15ee05f432785c114a61ebc5588ce10e9e297c1b38683094a218c6ad8dc5086a14245da8c8700e6007c1b980290006060c4b488b50da61f4c38a874f14be116c05883c30a9a008a014cd0b0176255457181df0c4a012c453402387c60c3200dc9690da6258c4088031095e216c42f887102be067a00bc009000625ac0c183dd097a013c01483cb07a21bc42a982eb013e0f8c4fb806900aa0d842538357063202340b08097018e1b62004c01700fe25ac46c80030ffa01ec03a8bb51ab625a40b284d909be31f41ee84bd030620c45b48ce1044e006c4b58065044e16741758003097a116c0c1800903ad006e6b789af12b601c41308d8500361fdc266875680371d3c3a68a5f1451005e6ad896b00061394685807b098233846668bf718fa2da4469862d00ea2ed41578655068e01fc64985790cfa12c4341868d11b220c46e28af710c6089c1f1817d10462efc52987af0c8a33b4681895500fa005c0598591070e2b8c1b782170046321c03982e1114e358c6be86a70956194431d864d14ca18ca00bc96b05d6000c03a80650126089c0b284d909be0f7425e845b0306005c4b5800300fe0bac03a8065044e136426f88d9097a116c0c1800903ad005e1ef895b082e01dc00781e7153e2454570820f0a16129c33185210bf61a6c040828b07f6006c07d813b01bd00264b4881100f225ac0018a9f002e1ab442d885d10de215c43884fb0cb21acc004407f800601d40c1807f039e088c145407f92d60bac001807507ba044c12f8351097a01fc26c84df08b6103c05e840d013902f6416823a813b10444ba408792d2000c1ee85cb022621dc40882eb04be0d440b28183116a0a2c1fc84af13c2030200bc96b07ba005c00781e7122a0d0c570407b80ea25ac00184e509b2137c46c808700f6089c059838702ca000c1ee84bd08b6060c03283e3019a012404e826303ce055c1ff8110813b08dc1b182e880f7024c0b284bd0006116c0c182eb017a04dc1b180a480eb258c4b5807512d2000c27288d90b3a11cc3ef808b1496060c307860d02f203e400d810f01f901d64b5800309ca342c2608ce1013a15e403d8ccd18fa324c5fb8b6911a62bdc0be864f0b82294c3d7864519da340c4aa8d5b00fa18b45e589630b1a195c1a3867d09621a0c26388d91062371403a89db190e01cc17088a71ac635f43538b7d09562a6c328863b0c9a18cc5da836a816b276c5da8bbe813b25ac04e800312c62364525859d011602d204ec96b12c601ec6ad8ccd05d613045fb8c7d16d2234c5e5858d0006139468588d9097a060c4188ce115ee218c02a817d0146193c2fb85c115c60dbc52985c90046016c0968ced1a06255403e8d5b12d6000c2728d0b0982338403d8ccd17ee31f45b488d30c5a2f2c4b1858d0cae0d1c0be864f0b82294c33284b10d061a3446c85f715c6218c4188dc5176a068c319855f05c2229c6b18d7d0d4e12ac32883010c75026644d889712d222d44b186b100f2027404c86c709120ad42b6871b0c46187a05ac2eb097a013c1e583e30dc6015457c80ff021a02d44d9407b89823384064857917ee31f45b488d30c5a2f2c4b1858d0cae0d1c649867d000625ac0438af702fa193c2e08a530f5e2ac4341886309ca1f4c68588d91062371405d8ae306de1724011805b00e6007c4aa84c712d2356c03d879f0fde35bc3a78a5f094a077c45389e90c9a18cc5da81a2819325ac00184df04be25ac17583dd097a060c027802907960c141f1805515f2) (q (ReplayFast.packedGroup 6 0x108c01582f3073a1d7200ec9630006108c1ee802b05e61fd44a280350062167c00e40318bee02c41ce86f313b205e401840358d0a00ac4b180030846060c117845b0a7214ec1ee82f301620e74018c0030fea116c307801d003e093c30381550d9a02040b08406805b00ac4b180030d3e108a002c243000900ae4a2800305561834014c60f004500965718c930575008e33487b7047100860278963044e00844b1816507b100861d289630042059425f846302fe079c10540218dde096c11b401f928a0bc43068668803b225c39d86df0569006e4b18bcb0b1a1b3a00bc59105e21dd43bc82b4802b258c25f81650dee080c09980c50dde0164201401396fa0c041c08be117c6026c31b867b0f79003e6498d9719521f6431b8d6f0a21003623180470309002630784c480031a6c001827b08c60b242c8894503e605944b186e508c6013c34d888d03e608bc0c282b502c21344000816e800f20243a0826106e1000e003800902860024001800f000e00341758012801b001c006877d0efe0ad2009c4c910ce024c113818302ca116c2f181790a72079429e89ed03a602940808493008100362d389688013003c2eb80030306002400784c908b6138c26e8383071210dc11380910a761744145400986a600240068007028500360078ac30006116c11380071286060c4b4881311f2038404984c9119a178c29e805100ad002600389410012175c007400992d2000c003800d00be2194434885b1232243c2148009002a060c40988f9001e0c4c4c986c7122a17ac2cd898d0d5e00743fb80b7029a11c2004c2e70006060c4b4800f0992001c0098227012608ac05883c30bae073412081190c260024092835b1156141405f898c802b001c4a0800312d21b4c003881311f21dbc42d84af111d004e1738674801f003c1a9401198fa324c2bc8a8c801f001c4a08003000e005c007801308b60042007c00712d220640078a170efa1dfc15a400f802e000c00a84490cce007c0038003002a005c00784bd07ba116c14984490cce006a00fc2eb07c60eac152829f14be05e41d4401b88b60a7c36089ab14be0f3c2a6817908a5005e00d8017000e050a00bc01f1b8600842608ce117ee20c45b48af702fa001c00d80171472276c469864f0af6294c63e8ccd025a33b468189630b1a2f2c3168657068e1844643833f0cfe01ac6858955098e218c00a800f1ade00945718b7d1556157c17088a7131635ec3538a990ca218ec5da8300803f00840078015003613046708bf710622da457b817d000e005c51c89db11a6193c2bd8a5318fa33340968ced1a06258c2c68bcb0c5a195c1a38611190e0cfc33f806b1a16255426389691ade20645be802300e60b84453898b1af61a9c6ad8d631aee36440128ae3176a007a012c5910fba119c27a819680470bac0078003030622d41ee84bd000e23e422d89630dc60cbc02a809502ce028c17c402192d2006c003876b0fa61b4c2a884fd0b3e168436588b503120af444c8719083d007e2e38579192631f41b586330c9a18ec32886a91b1a1584267833b0f62218c2a4401b85ce0e7400a800f0eba25a400388f905ce0f0c4fb80b100060e740c1845b085610e440c817913a203740a08123008a00d44978925010900560018007001a004e44d860f0c1a02844b440118526050a007c00712c625a447c8a950efe1df415a400991b2003403140078d92001c0b28009000625ac1ee84bd044e024c2b382eb130a019437b86fb046e083c570800f0cc6142c48a85210bf6020457e400792d6000c004845b097a258c003801509be02ba003cd5b000625ac22d80090526342c6708bf716d2234c57b817d0c9e20c44b181830892251400b8a390af6294c21289db0c2216345e584bd176a0dac3198c890cde19fc00883ed0762008467686890d1a007c4aa807d015e199c01e88bb1b8a0a7c52f800700060024224896b0022199c153845b0526258c0c183ed12d200f405d8909112e00940ed896b097a0bac0348321065a25c457e8aa30e7d001e66682e109820bac04f88a70026358c35081df1afa12ac6b78651000e18ea00ac003128a1674045803d0892060c0d480a90072116c1498945097a237c21882ef01721e644f640139b06104c1928a51082e0eec04488b1006d0046001843d17ee2da44698af702fa193c418896b08b600241498963030611244a28017147215ec529842513b618442c68bcb07ba159c5da836b0c663224337867f1ab600f445d8d0b1b8a33842bc8011000600242bc896b16d22bdc418845b0526060c2248945002e356c01e88bb1a1602ec0418d6f00260052008cccd09820bac38380c30d0633b43468d0312aa01f400d845b0306013c1e588d70021006e1d882e1114e358c6be86a70956194431d80071ade00542c8888d11d605e40164007992615e443189630b1a2f2c001818310622fdc4668b7d000e2b8c2c8888d008600aa00acbf716d2234c0be864f147215ec529842513b6184464987a7156225ac26c84df10c6258c2c68bcb1b8a338426083ab00b61a0c5da80730d1a007c00a8955114e077c6c18d8508260c9420e80e9077604bc2fa401795ee2df454d401595c6258c2c68bcb16d22fdc67089e916fa001a004c00312d60f7425e8dc519c231f40048015003625a46ad88b5002e342c01180170936) (ReplayFast.packedGroup 5 0x118415a873b0b32098404083b3080a230410f8416806f18e43358045021605740aa402d8a1a1bcc1d98598804700f42ce89450c1e022c28683b30c0d004e00189450026005a00fc5910006183c00f401395ee19cc4188005128a2df45c28a4d0c9e000c033801b00ca089c01580b117ee059425f8c93073a33346b78ae300322bac15f8a390af6294c0118c7d002222d433284b100263334002800300ce00ac00d8ae3057e2fdc57b867310622df45c28a4d0c9e2bac51c857b14a6008c63e86650962004400c80b110c612fc179839d1ade365c0a986091b8a2da406c8c8700e63354677868b005a00e45da81b90c9a356c288402d916a05944a28ab900521194387859f0c0e061404084030619004e5e6812b190e01cc66a8cef0d1600b45da8d5b002500b623281850c72209c02486ee8047000c00280670056006c00c8033004a206c40e897b000a000c033802b073a006c05880190066009440d80650dde089c0b282f30046014400e87770c72136c2708383136a045c11f836d006e032c4f2401390323714571886317ee365c304803916d2004a012c025101e2ae2012c0650dde089c0b284bf140a209a011c7f5128a001c38087cb0ef20ad200dc963003610ec00d89630c1a000c2ce89450c1e131433480530d3a1ab40c2808b0ae61ac43fa802b073a02c4012802b0162258c30689450c1e16740458003007a0ecc2cc8022804b22d401183650c0e260c040830f0c42038c094803f0bf2013407b852d0fca24a448b8167037a00b42388977099a09aa00dc9630036000c37285910d3600143fa89450c1a29c430782b5008619a428686df0f9608243a082330b5a1f842ea82748037000c00d859f0051006e57b8673106200145be8b85149a193c2e08ae315d628e400d8ccd17ee276c078800b1796258c2c6865706ea1844258860916d2023c66a8cef0d1600ac00c8863000635bc6ad896302a637142c68bcb16fa365c2bc80290c1a00940b681730a22034c4a940399b0a294441a883902460212014c60d005100de01e8165097e0bcc1ce82270b5e276420b85b50392055420289e1026219b201ac3e504b500c603082ca800b00ac002800309ca019a009c0130a21007613b806c800b00142eb802a800b00ac001800509ca019a002c00312c62514002801d12d6248c323402d92c604e43598594803b0014001802b12c61b4c15c88b5073a24243b087d3057a1e8452081db07e100164b1800300560014147829108450016001894512c6007403180050dce1fd4466873a803b25144b18003005a007403685910dca1f741788043116a148c3ba81b30099007600e89630006))) (q (ReplayFast.packedGroup 4 0x5c57184f310622df45c28a4d0c9e00243ad8819176a208c52980110af2324c63e800b0caa0d1c33e84b1002618245b485c708de321c0398cd519de1a2c6e281650fea00745e6836b000e00240028819176a25145be8003003e005c57180130c122da42e38831003a2f341b58ccd17ee13cc5c28a4d0c9e208c52980110af2324c63e800b0caa0d1c33e84b108de321c0398cd519de1a2c6e28d6f1b2e1d343a380db0c6619340078779130622946ad8510801f206c15a4007800e014429682850eee1b6c0e880db094a18cc6ad800e803b000c033802b128a1674357881d103601e445a87f505e60e74307808b0b9a034c2868669112216641b28027067a020431486270fce16540118051003a1ddc1c881cf118213840e9813f090e174a011c5730d6216740588128801322d40018945002e004c2ce801b02ca019c25f802b05e60e740148465049e16640c28081080600243c586ef118200bc187808b044e00c2004c005128a082400188b50c1a004c2ce8ab900121f3c467807900ce006c01486af12ee23fc3bc898308ca0dc436182611102008c37c885507e1008e2d8852d0ea1007e00f803d0026167400d81650006001403384bf005625143fa839d0162089c032803300321bbc012881b004600dc01e852f0b8a00b201bc037101e) (q (ReplayFast.packedGroup 3 0x26005881d103620643ad8945001216740038463005600ec001806705e60034005881d10361d6c004800708c625142ce81850006013c46b808b005600ec03382f3016200644ec830d0c1e0ad407c824f0a3208dc406824c801b258c25f8035001a269c1af86f706160b141c88115045e0614379860f056a235c2628599047601bc071400b800a2514004859d00061fe4015800700760e740338021011622d401482b30b32020401140098006019c01580070076008402783c50162118c4a282f3073a281446b8029049e167c3bc857108f603bc040825513321e1a003c01b044e333400f8003000a019c00d8bf7128a) (ReplayFast.packedGroup 2 0x25844af896512d20014518800300021d8c30681048003000c033802b073a0bcc003803b08c600240008963006a258c0c282270029000601580b10876000c372859108c60f1402781c1023a00040b1850d0fba1b942c8860d0cd208e41dc8ac90c6a1c9428e8795014d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800a40000044800000000000000009000a0000004102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800a40000044800000000000000009000a0000004102000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800a40000044800000000000000009000a0000004102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 58, 85, 87, 100, 103, 171, 174, 178, 202, 205, 207, 219, 235] 0x8000800a40000044800000000000000009000a0000004102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

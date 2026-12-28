import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11f88e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc4087f)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11161b268)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x109151) (leaf 0x106605262)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb5563234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e635270)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcd593242)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12222408809)) (.fork (leaf 0x19a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x130830)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe65c5388)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x116e2626c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10c611266)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120890)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11462126a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x124898)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b826)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb956b236)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12263d272)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd159b244)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1035ff3fc)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3d479875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb155b2b4)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61dc39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10e615428)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x129e4c276)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee19c23827) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc758730c)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1358ba)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd5da4246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a625449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10760740c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd43a6)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x139842)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 17 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x150870))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe75c738c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c436831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdcdb224a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc05792f0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b8c6)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x202384688a1)) (.fork (leaf 0xd219c32849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f73ec)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x128820)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11562326a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2644b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10a60d418)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xd2d9e33a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1318b2)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1111f5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb355f2bc)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11c63126e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdfdb824c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x110619268)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc3d802fe)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12be50278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc6d8623e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4f01e)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfbdf03de)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12781e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63bc7586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd55a3246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x106e0640a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xed5d33a4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 24 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xce595242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x13e2444788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x101dfc260)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe6dc638a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11762744c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x108a0f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63cc758db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbf57723a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x126e46274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21a433865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfedf63ea)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe45c124e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x114e2226a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x109e0c416)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf05d9256)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba56d236)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12363f272)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd1d9c336)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x103e003fe)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb255d2b8)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11b62f26e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdf5b724c)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc357f23c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe37a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x113e2026a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd65a5348)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x154878))) (.fork (.fork (leaf 0xe615429813) (leaf 0x108e0a264)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb8569236)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x10415f) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x122894)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe7dc838e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc758e3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b324a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14426)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc157b2f4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x121812)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf83ee)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10613f) (leaf 0xe5dc4250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13683c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ae2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x10ae0e41a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x105e04262)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12a824)) (leaf 0x1e62cc49833))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4561234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe05b924c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e440879)) (.fork (leaf 0x1722844c889) (leaf 0x63e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x110e1a268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x19224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfadee25c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc4d82302)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d84a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc658523e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe0dba372)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2b44e88d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11161b434)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd4da2342)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x106e06262)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb5d64234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11ee36270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcdd94242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44680d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1308b0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe6dc6250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11762726c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc9d8c240)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe3dc037e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d4568a5)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x114621440)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b8a6)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb9d6c236)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x122e3e272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd1d9c244)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x103e00260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb1d5c2b6)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdedb624c)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x110a1f)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xfcdf225c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x17a2d44e895)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11361f26a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd5da4346)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1328b4)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb7d68236)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10115f) (leaf 0x1398c2)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x122814)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe7dc8250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdcdb2362)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xd219c32829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xffdf825e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1288a0)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x115623444)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102139) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x105603262)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x110619430)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12e82c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc4581300)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c651278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xce18c23827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc758723e)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfc5f125c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3345688d)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd55a3344)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee19c1b827)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x107607262)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb6d66234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11fe38270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 21 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1025fd260)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xe75c7250)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x117e2826c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021c436851) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2022043f879) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbfd782ee)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b846)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xcad8e240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xff5f725e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe45c1380)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a60d264)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbbd702de)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd259d338)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x131832)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11be3026e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdf5b736c)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c8c8)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x120810)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12f82e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe35bf24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x141852))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x124818)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa212422809) (leaf 0xeedd63aa)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb8d6a236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1035ff260)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x129822)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615266)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e80c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x121892)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1005f93f0)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe65c5250)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1368bc)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x133836)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x105e04406)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a8a4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb4d62234)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11de34270)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe05b9370)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f44087d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x102159) (leaf 0x110e1a432)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x15226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d653278)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf448444db8f9626a43e244af92061c4425744d78e46095a26ac48b090113166a98d491ab635446b18d591ad635846b4841e897f1eec141431f920e0c7c4b3831a863f0c7c48344bd8d62242a259c2a5096512d6358847289631c443208498895f240c3fd85950b85126628f886f0cad0b8617082db04f9121e1fd8403010e106414242298f8608a43e44473918a1b5a236c2950d5a183c3054469852a183c31e860a88cf070412e445b91aa1146457887911ed110e38a871d122d10fe481809d04d2037a21bc3e7095211e2215c34f06a209f2213c5c9120510962108423868e0d0c13e442185ca0cea192c32506560a1220fcd6d1af90c4e1898bd488130c4c5e9440786262f42202c313179d0fb61898bcc85570aac57543e985562ba21f2c2ab15cd0f561558ae487a70aac57142d385a62b721e8c2d315b50f1e1698ad8878b0b4c56b43c385a62b5216ac2d515750f0616a8ab8877b0b5455b43b985aa2ad21dbc2d515650eb60058aaa85ff0bfc52c438d85fe295a1c5c2ff14a90e1617f8a5286db0bf452542d185a228d21aec2d114650b5e16b8a2286ab0b5c51042e985d22852166c2e914250b2650282c9059a27da1a6c2c913e50d064808766867f23f43af415991fe0562058c8ff0161028647d80a080a723ec029404f91f6013a19dc3a107210cde2cf88eb0e050ca634686170cb90c9e2f885f3122d0c4e5e4800117950c3e37286e70dd21bac144830b8f4a1ea448b4305904e20a414143038cba260c32d42fb945628b404fc09f12110b56557829515610b4e568862315a50b3e55e8943157d0b2e576863915dd0aae56f829915c10aa654d8a9914de24f4538400b80162a54542400b86060c1417f8a5b05fa293417d8a3905ae28a416a82ab05960b3c16982a9001635ec6bc89b88017002c4e342a985522752169c2d313bd0b3e16789ec85970b2c4fe42ab8556283216ac2d514350c1652e8a6c86070bfc17e82d115022a0c5378a7114ba29a452c8a4b146628ac49a8a2c85930b244f0828f13c50b2616489e485ff293c14b8a5085fb0b4417d8a3685a30bf417f82d1059a0b245038a09140227d44fb89f113ca04344f142ff85d2285a17ec2d714490bee17d82e905aa286217dc2d7144d0ba6507800314210b5e50e8293143d0b5615582d114150aae16582ab13f50b2e16782cb13d50b3e16982cf13b90b4e16982d51af235dc4db42d580162712169c2a913a50b4615582cd13f10aae16582ab13d10b2e16782cb13b50b3e16782d11aee35d44da42d18016270a167c2a913a10b3615582c913cd0aae16582ab13b10b2e16582cd1aea35cc4d942cd80162702165c2a9139d0b2615589d705920b2c6b88d6f135d0b2e00589bc85930aa44e542ab85560b246b98d7113610b2600589be85572734154c8ff1391002e47d89ba801300244c0800a854f00244bf800a854b00244be800a854700244bd800a854300244ba800a800f00244af800a800b00144938006853300144928006852f001449180068007001449080068003000448f8002852b000448e80028527000448d8002851f000448c80028513240447e8912850b23fc47d8910850723f4480890e84fb23ec47f890c84ef23d40054273919e002a131c8cd0015092640b800a848f1dd400342438ee6001a115c771000d08a63b7800684371db400342158ed6001a106c753000508163a8800283d31d3c00141e78e96000a0f2c7490005074e3a2800a83a31d0c00541c58c5e001a0dfc62d000d06f63158006837718a400341b98c4e001a0d8c625000d067e3048002833b181c00141978c0a000a0cac6030005064e2c08006832315fc003418d8afa001a0c3c57b000d05ce2bc800682d315dc00341678aea001a0b2c571000d058e2b7800682c3152c001415f8a92000a0aec547000505362a280028277150c00141378a7e001a09ac53d000d04ce29d8006826314dc00341278a6a001a08cc533000d045e2988006822b14bc00341138a16000a088c5090005043e2838002821b1414001410b800e140c0024109800e14040024107800e13fc0024105800e13f40024103800e13ec0024101800e13e400240ff800613dc00040fd800613d400040fb800613cc00040f9800613c400040f7800613bc00040f5800613b400040f3801213ac00540f1801213a400540ef8012139c00540ed89c60022075c4e1001103a626f800881cf137400440d989b6002206bc4d700110356258800881a712bc00440cf88ce0022066c3d30011032e1e8800881930b5c00240c785aa0012062c2d10009030e167800481830b3400240bf8596001205ec2c9000902ae154800881530a9400440a585460022044c2a10011021e0b18004810b05840024081826a000203fc0cf000901f6066800480f7032c00240798192001203bc0c7000901d6062800480e7030c002407181820012037c0bd000901b6044800080d30204002406780fe0012031c07d0009018603d800480b701e4002405980ee0012026c075000900ce0398004806300c4000402f805e0002016c02d000100ae002802b000d00a60028029000d009e0028027000d00960028025000d008e0028023000d00860028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x152c48580230042003c00680b10f8a1f2c05c88c9003e056c22c83e70866056448581d9041905660ac841107e60d4c241420d92160f9c21b848112e224220cec20d0339152e48185a10a961cdc2c7454b8ad6241c250857f09ce06f40df86170c3618cc27a8577038203b40fd827f04aa07bc1358491076a152a2d0c9030ad6137c0c3857b09b5163e3a085768b0314d42ef457f8a0a12842bec6630ce619622bdc9030ad6137c29c828902d205cc2ab854f121215142bb87410942139c2bd828303ca07a43ca457b8296065427a81c103f6126c0f745798cfa0a1c27a457784ae2554129454592061c442c485c48a73085410d879289bf169c2d984df0a6b26242f044a18b4a16c42ef41bd8cb206f432b41a59a7a128469f4187830e06920e2c1c5037e1952293c64111ce216a26fc5a70b66177a0d2c4df051102d605a84c71216241400680210ad602c405b801d053a205405a80d9003200e401b8903007a000c14781a5099602d20d2c86f0c6e23a41048741048a08f4282853f09da069438d853b0d06196c0a5854503e9082601c8037120623a431b886f007a00bc29a853910b614ec32c872309d609740e7873908e619ec28240b5920a00dc01e802f006214c448589050ad6205401c8037120600f4017803100060a3c2bb8741016a0824001803d007200dc48189050ad62054018802f0aee03b43a08801100614bc2b787b90a4d082610484ec8ab7241c22c831c8a63156c48142098e4609540e7820908e6188430f88c50a621b72293c86f0c6e196429d85268aef20542b580b504ae255412940b592061c442c480b50c6612bc213880110061ee42f485e50a1621bc32c45758b0a15322b9c619051115c6483845d063913165bc84c48adf20143fd8390895f240c25780b5100a0e422adc4e1016a13c427644df89be091c3c94555891a11fa26ac90b095213522a5c46b122912b66a284ad1a8d0da61b3896506d113160508b99172a2eac5d48bb9176e2f1c5e2831308122f945f18bf317e230045ff8c0f172230346108ba7183a2e3461a8bb518622e8c6258bc3188e2ecc2038c6317822f8463a840517de32245ee8bfd193a2fb46058cad17f6306465d8c09185a331c60a8c4319a630a462f8cdf187e31c46758c5b190a33dc6368c991a0a32046548d11192a32e468e8ca5198a349c65b8cd11a62330c66e8ccf19ce336c6798ce31a0233c46868cff1a36342c6928d191a5e348c69d8d2d1a8634dc26244df830e137a2a4c2231229151e42c89ad10ad14de3478693122d11ae151846a883b33ec20e8cfc88d710d420a845308d5078669e849d1a7d028e3ec8916814335341528d4e803307842a381e10a6e0a3c01b803d0072240c04f8905047a091406c856b0006008400684cb10de23a448383bf016202cc05b8019003a028c14e80a1126e1d0431b85050a7e13b438d81a50a761a0c32d814b0a8a07ca2a3c4c712151516052854383f60a6a0d2c039006e240c01e84ed0e421c6431b874110de01840018031005a0a3c006885b10520c1427b8585034a15342e3888d0bca17ac114850b0512196c0d886888a7f141431b886f1002200c29786590cda216c29387b70609141628289048a7b06c40dc86548a6f078429f8039051e00bc01b803d1206027c48281e10a6e132c31b88e910de241c2b584c7077e14e442d853b0cb21c8c275825d0e72073c46284730a7a226a29fc4c7121514f631084f68a77241433686690a0914e601c863710de00dc481803d000600bc147800d10520c1427b85850a9a1af412e872309da109c32c8801100617a42f2850a8a6f0784482856b013e241c1df8535098e242a29ac037120600e4388803d0b12109c2f285e9016a200c4008003051e23b431987370e061ae427b850b10de1962299c6bb0d720a0a0f0c9050ad600dc481809f007a000c01781e10a661fec257858b102213b42e3872309e2179412a890b0382073c39e85068a67078448389050ad600dc481809f007a000c017828f077e14cc01b8903013e008400689050ad6241c05880b30032028c05083bf03c203b401c803d000600c44008805100613841c8890b06921d0443786370a5e1964347850b0a4e179433685da8a6702d4276872309e2095448581c1039e1cf446284730dba06ec310853189ee08a428187c889ef1edc27b452f920a16ac2db85de8a4f1a3c349850b09c61f243ec89170a23237447c41a5920e069418e88c509af0b1c3e141e1920a00dc481809f007a00bc0f087fb095e135a0f0c907120a15ac01b8903013e00e401e8003005e00c40f083bf0e22162405a84271002201440184e10bd21794484839112160d24319851089af135c27645118a1621bc32c450b8d261a34271850984520a22283c7b108e6231411486dd03760a22282c5d91322176a281c1930511140635a86b3050513166a58d41098913fe68a887b1a2d13b62768902816b240c38885890b85006e00d80b482c3058414144fd83b2094a270c7fb09c113ee31b885e89f3065432b44f78f6a0a0a27ac6e1134a1b62279c1cd091611fa278c72309df073412a44ed8b8626442e041e184a6078412b44eb8e46119a274c1910511139e32b89990ca906760ce828289c722ec460891687ff0ffc4b2840089ab242c0e384d489c3201448483450721137e121828889bb)) (q (ReplayFast.packedGroup 6 0xdac11284dd16ea2f6426242638e7214042b488c5016e109c26a889a8163241440a80b501b200e401d8037120600f40018025051e139c24984cb0c6e23a439c86590d1e1a4c1318569016213b2279c5eb09c5137e3ee87d705111356147800d060a16143db85df0aea17944468508892718dc0de42638c6e12d440088030a7e138c2af85650512124c14183050f121e2c0cb889b10b6228c3df87c110fe1ddc1318916896b1dec4138854895f126c1b1449385060c1431e885482c7240c0b984f502c605942e040b580c200c401680b5063d11463bd879486370c6c48341e7964e2cf20aecb73044a2dd20adc7cd131a1f1a05ac039007600dc481803d000600bc018828f016a242c437836902b618dc0de415b82b62414485886f1206138429881870e7220541b484e70ad2079c0ae857f0dc21b5c0b988c9051214e43e5848b07b20d4c241415b82b6242a0f3c18703ce1dec3ca875703ca0a240b187ca82bb05740cb828283cf079c1028794833f1d5c0f382890ac21f0a05ac19f016a00dc4818039007a00bc48287390ad21142235c68d0c62183432d4451918a187c36b86d9096a1adc0df82550e4621bc273419f90de02d448285690e72231440a828f084e1f2400182290512064c36e86b709ea00dc48185e5005e00f401c85050bbe16240cf857c884f23143da84f70a02063631086d682e7240c0c681730b81067e39182548277067c27c40b590de00dc481802f007213c401e80b50c6e06f205ac427016a241440a8907005e00dc481803909e200f41dd83b50276114433a86690cb1114627884fd0ad2141209dc05b007200bc0168037007a241401d8061000600c4147813b0e8215da09dc90309e2139c04f890708a213c4273809f120e169c40088030b6615bc26f89090a8617741a4813b051215f431b83050cb21a3c34984e30a22245c15287d50f9a1d943b1831d0506115c2368613093615dc0e081ed04fe12ba228c1870c6e196434786930926240c04f84f10a72136c09d843709aa230445d8305122e0a9c46988f708a2216c458857702960704235827f0a9207ba26ac7cd09ee06542bb828709aa1a12249c28902c6155c26d8909058e15dc0a581c1063a09fc12a845704d6245424984f289fb19b433b865889e7088c0f744d58b96173c2e244378f3e10da257c26b1229109e4828815120e0eec213886f007200bc01b8903007a13c431b81bc884f00e4017802d006e00f4482803100c2000c147886f120613c427689090ade0d244018801084e157c31b86590d1e1a4c27187c90fb2245c39f85050cda1442213c90309e213b4484856f0692200c40089070512109c31b86590d1e1a4c2718463063a0b1c43f84d4884f0a2448184f109ce13b4484856f0692200c40086370cb21a3c349850b0aca12bc27985d1084d13ce27189070a22245c3ea87cd058e1d8c18e828308c2065434244278b9a109a257c5cb0b9e109a05ac907005e00dc481803909e200b401e803b00c2000c018828f0c6612bc4828815077602d443781bc816b21bc39b89030b12150c144863309e21964347869309fa15140c385390bd602d429a84e2816b1f343da80b4895f241c0178037120600e4278802d007a01840018031051e0efc1dd890509da12bc2c4880110061ee421385e90bca21bc279454382c605a42ef4535854e235c47b88850e0513f627886330cb21a3c40088030ade24241a484f2854734a41518d2a89e71cdc3198907037a1964144869309c613cc231831d058e1f343ea887f122d135626a891689e7138c27989170faa1f343b180b489e7237c47c44f18e221c8c25084ea89ab1f543e644a192ae0952240c28709f910de2f5881a87e71c4414384ea86d31c44278429d872625bc1c7419d98c231d20afccc90542332a00fcd49003d05664b88480816b1c442c488e70c8214cc3814019807200ec01b8903007a000c1478905016a205400c8159102a15ac05b84df099623a40584159898e242a05bc5a50b6214d425040b18c6e21bc32c81bd0a76061c42d84db060a14e42a78288814302846a9401f8142354200ec369121100664378905005e006439b87410aed006600c803d007600dc48189050ad602d426f80030072007c31b84a1037a15140b482890a7217ac14786590a761a4c347818709ce1f143e5815f033a216c46d88e3117e245a00cc28f000600bc01b803d007600e400c8905016a056448589030ad6141431b84a10cb219bc26f81bd030e139c010800d016202dc00e829d07e614e414485571212052c2bb81cd091a03b412a81ef12ba150a1f9c90b0f8a1f2c464835309e508363be879482b70f6426a4159920615ac26f8637094206f40c3857b09b5007e05a89050ad600e401b8903007a1ce4250801f0c6e06f200fc28f000600bc01e803b007200dc48189050ad602d402d80610032152c48584df094215fc273801f02b214e414481730aae24240a58577039a12340f7834503f611fc46486d882b3007c01e8039006e240c482856b016a1284282828f000600bc01d84df030e016c03080190a96008400680b10f8a18dc05b88c90cb20074337829d121615dc0e680ed04aa08344ae829a803f00f401d8037120624142b580b509be000c01c854502d20a2429c8505094218cc32c866f0afe0a3c0178907030e00c402d80610032) (ReplayFast.packedGroup 6 0xf142988bb8878b13ac5e343b988120ee42988bb6877313ac5e24385880e0e142988bb4870b13ac5e14355880a0d542988bb286ab13ac5e0434d869a0f941748ac7078d0d361658af485f70bec1ea83c507722b0a17dc2cb15e50b361c2849305f60d54166834d09e5177640a8904833f07940cf45db89362422285c267029207ca131c3a5121104e614a83dd027e04e2104c8b30a15050e10f814304c608221c4c28f0711016e20d805a8a230a540bd8153027100260048510816f02dc48245d9852615d214dc3bf0535119e1348466890709544a5825882d70a6420d814f035205140b5447d9216120c4ac847c8a87150c48240d1852e034223cc4791215175e241890a800f001c3a3436386c624222eac0010ea9136615384d881bf037c48145c38b86240a2e0c5c1120517162e289028b070a5c2c140af8ada23fc05740ad8ada23fc05642af80020aba2a0c0030a81174e14a813886c30d84484436586ca24221b3c36712110dae1b589088ba30a4c04540e381c6240a06dc0db1205037606e890281c303844814035851e00d216cc00505b1173e14c816a8107000c04145cd852a182a156c00705590c6618c89068b970a9c47b4317862e241a2e4c89f1215171e451890a8b6f002447c45b39136242a2d8c8a5121516ae450890a8b4f2274485447b88f6242a2d2c5df12091536149854c8b47178c48245a18bb224122c7c5db1209139600484e4877b18dc437865a87171a4c439865a85d30ef41c58aa3154a0aa45428a8b14ea2974174438b8716163c2d0838b14ba0ba453b8a5f070a124c17d8355059a13cc1a689ef125a27c22d0c38b14e229d452e82e88b1f29bc53a8a5d05d115fe64684df191d0bb617682f504f915f6590869516450f8e1f1827c8af7216c4d3885289e713cc5014037806e350a2bcc0371a810e2e1c58a9085f70bec5174493892628fa2b5c1cb08d5152e68f84631a4115260f8894503e9151622f845712290cb661c832d187511ae149834708d514fe5b986ed16e90cfe48482bd03ca085419f453596e61bbc5ba4531975e0efc5d6450d97022dcc4ad8b748a1722d448482bb07f5142615d849b07f50e661ce83b5073113fe2b4847289fb1e0428b879489f318f43218282877f1cf448241dd84da09520edc1dd03b609f21d6c3bf120a0dd62b485d886bb05e412a431d86ea242217ec31d120d0b56147850c85a719343238282859f105c1ff42ab98720cf461d400b859e13e415582d305ae2b3c16a800b14ba0d7453283ad055229e2005c3ad05520bf453e8a9300162ab227cc2cb15f10b3e5868b0b09f20b3c57d44f985ae2b2c1e883e907830b2c57b42d7878213e41c58a9305ae0bf453f44f995520e2c5478a8487170b5c53d8a5d05d30b2453042d785920d7453342c9871613e427e82d705d213cc16444fd85f628c227cc493148113ce4828a010a5a27fa275cbbb000e2ef226ecbf5000a2fda26bc90718060bcc60244d5920a32f440a8cbe898b34544388d16871b35741538d5e85ff35940048d6685fb0d7453582ff09260bf4524435d871a131417d835c898b124c52244bf920e2fa41638be6846f2dcc11b8b74895b242c280803b1135124e51d856d147911fe54c8a9b0c0217f4144446b812a022a213c8d310da21521f9c81d10d221621c4c5870a2614321c0c5850b0e0a0a1b6c86710b106e634381b9026e0a220c8c90502ce06442ed41b98d0a06e4343408d85260db4046808a86db01bc03881ee864321544ce885c863f11fc48542d1903e20841414165920a17740b2828d8bce0a22131c93703e5082610f814303e9078620c841b050906c64838321102a24120d2c7a30f5a0a220b2c9050bba05942ec40d989120f7c24240b584420a12058c09d01b501860f7893103e5016e0a283fe807b1a8434f891680771ef425f4019803202d4263890a80330184018802d00320c7a01cc58b0fe900de0f08908803321bc05a84c700b62c8401c8afb005e2bb402c8a99075a0b5452e802d13fe0b2417482d705a20db417f8a69006e29bc53e890305f628c4523838d14ca29e45498aa707822b3c16982ab15f22c2c01e89f1069a280c1668355145e290c1c58a6114ea2a4455183bd159a0f441f48af7160e2c7c5998019147628fc1c28a5f14e62a3454f83b915920f1c1f28af516062c745978b49016a03640308031051e241440a80b10e321c6c3908b4b16b6241c265863711d212d41c48381070e32845428cef15122a741db8ac5078a0f545798aff16322cac5a28b5716e200ec346846b0cb60a0c27b81bf036216142b280b704121d042ef85050bd615e4344888110fa0c7427184d6807702d44748637096a00dc4818003051e098c01b89030e362d2c6b2805b164200bc1f981c1161e2cdc5898b41164e2d4c59e8b6d169e2e1c5b48b830ad200dc48180390e2200bc275828d175e1c6c0e08b3707e62c3c63c80b511d2355c01d8637096a342461289070e42357c5a58719177a2e243918cbf09fe2bec60880611872016c590802517ea00f40018aed0062300c016828f016e135466b885b110221f429d8d1f063a196c163814b17d2136c55e8ac107860f4c5788afd16222c9459d8b4d16ca2dfc26f81a50c220a0c27b85850f8613cc2ef41a58546057c6468909034a31942568cb1173a338420e849b03e6))) (q (q (ReplayFast.packedGroup 6 0xe6e1d2839a8fb316642ce82828f8b091c10d87c48faf1a442ebc6370e9d1686472881d114d04ce46288c90bad046601f8034821f0464099858e821b043c08685a0822f169408b85a08fab242c46285c88f9b17a42f5891680bb006402e803481af0ff41fd80d70e8d17662b185d88f97240c38d851f09d91eee43784fa8f5b21c43cb47ab856a1e923d3c79704561e52194c63706511e9616282ae8087010c01a47a3920a15a4282479186660a1230bc4a909090ca634686170652261c32f478f886a24520b8c28702e11e3634682888f1723142b487c28f1310746804773813a1dca3c1ccf119fd12ce5b986f116e9123e3a3848f09650bee24a84d88593158c36b42a985920aa417d47798a46147c06d4411983230b202cc0df00b2036a0d6cb21035a2c8a206c40d12ce104237ac6f505111d363a6865a8eef0f041f4477596962d4a3b9c14903d91dc65b986f516e906ee36e81bb0dad1dbe43788548edb0bc4175827c8ed707540eb827c8ed307240e5827c8ecf3194636476597ae0af45ec43b399620ecc659475f8ac21f240c986dc8e8f105c3a34755918a15a427f81bb0db917262d589ad0b9104963728754823f2a6c54c811f024a0a123abc5cd05051d5637589168d17321464c4137826e049c34541b9820a040409381b882e305fc129413180d605c208ac131022a163a3a9c3a507211d4627c88548e9f0ef43a6c9930cb11d2e2b489048e930c741424747882a245209ac127026a163a3a2c6e905111d0e148891483b70bc417581da8e830e544b683908e7b2d4c5b3472b90de1e5a274c9050ad21f2411484e90b491ca628b82828e431ba42b086dc8e3b0e941ca471784a6252412c47138a3a1e5c09b86588e13187c37386de8e0f24142f2855f0b491bf6246847a8de7147c43b87948d9f15942a6445588aa10ca35fc7110d7d1b26141864505a91b0638586bf8c661c0a324c51505a919163248645050518fe31f863b05051af628b82d48d6f0f741ed827c816300fc05843ef90560fbc48546a18eb6175224ec6410e050f8e24e84890b550f861f083e28163240c13a80b08c2b052422582bb0a1225dc1fc4171807e05c401a4607856a0aba0d4c1a903560a12302c09d06c5180e244848487670ecc484460185ee0be413e445b9046209414142a78ff20a9c38e845a81c7240c071893301b9101666c8cb5080917f66488ca28bf731a464145f198d231f22f1cc3f18a90d561aa8c288bc3305461444eb982a30ba26bc4eb09ad177e5bc8b8c8aeb2de45c9453187a62d8a26ecb4f16c5134e5a78b6887870f0c59e42a385462c62268caff163113161518b12897f2bfc58943ed87da181c64943ed87da181463f43ed87da180c63543ed878a180462b43c5878a14c462043c586aa13746154355897e0d541e283ed17bd12fe25f8c1686ab13141aa85fd1749131623285fb171d119621b85f116f510de1e985e316c90f4e1e985e116a10f4e1e185df167d0f0e16583d316510b2e15183c316290a8e15182cb16010a8640082a1086d0f262ee83c881170a4c04981d70115113e3db855305261abc2b28574883f232c45c43cf91e61da205dc3cf01750f36232844e80af119402b43b789a60f32097c4d3025d0dfe268837e8477134411d412d89a204b2164c2c90c290bee1648a8b05f6131455042a385920edc20f8a8c806f0a8c01b460d85461832304c6090c191a7e67b8d068d3333e4682469799ee3412343ccdf19d91a1666f8cea8d0732b420446779916327a33acc89193d19ce6458c9c8cd7322464e466398c231da317cc35189518b661b8c4c8c570f94610431397320c4a314cb9b0625189e5b88b848c4b2dc45c3461d968e2d6a005c00b1669186e0058b328c2b2a2c1db42c98c2a0b24531461594be29da17fcd5705fd0fa66aa82fe87a3355c6ad43c19aaa356a16bc2d716390d3616b8b1a80170b5c0058b1e85d30d3458142d78c2a0f041f483d105d20b5c5664615869a2c22309c34d16090bfe6ac82fe8143352c05040379a7600da306cd39006d15e669b85788c1734d42bc42a39a260a8a304cd11054513ce68784f289ab343427944939a16124a204ccbb0811101e65c840682bf32dc0af84d51985057e0af8cce8c0f31ec302cc670c07314c300cc3d0a63309c26ec4bf18250f965f283e487ab2f8c1ea43c797c20f1a26bcbdd078912fe1f684d709ba2f6c25f8bea89bb13745fc44d789ae301a189cbab06250ee65d483b8870b2e9c1c244eb97460d521f6c5fd07da13ac5d08531176113ae2758bbe8bfb2e2c2fdcb770be32d842f1cb4d0bc32cec2efcb2507a72c441e1c2cb15f90ede54f82fa8597131416583d307862b0454e83b685970b2c57844c59512107e52f8a72859b27c4166438d93de0b3217fc41f05fe0e346b142ff85fe35aa20fc41f098a0e346b044c585fe35a2151c2a31a4e131468e42a3854634c2279c4f31a4a131468d44f3854634ba249c4931a46131468c4493854634b2204c40909aa331a204c15f19a5101e20384d51989101e0af8cd0880b101426a8cc0880b057c66643e587ca101425f8bf2880b137460043e589ae303a1eac3d507ca12fc5f843e589ba2ffa1eac4d718190f1e1e383d5097e2fba1eac4dd17f90f1e26b8c0a878b0f141e384bf17d90f1e26e8bfa878b135c60443138626) (ReplayFast.packedGroup 6 0xe163ab838489af1d5c26b43b98eae0ee2314c7570c510c4e3ab831286ab1d5c1aa43c58eae0f1249dc49b02920fe44bb83fa8b6326842d847cd91521f3249cc58b0ff61fd249ac28704a524ce46487b1114d24c60a482670ed202540f64401828e106c20047759702143429f8774925f126c0f648eb893e22cc0f64879987230ec15587908cbf197c4c3865c8c2323ac22dc6ab0d81021e0438402844703dc07d86310c22188422d421d8446087448a442b802e0044215485f90c621f442f46ad8d5a1abc14141a59872069461d45ff92161ee42d945c1920617fc28d85c08eaf2e7c13d8b9c85af21e416b85f5162d0b5e16b8b2e8beb2c845918951161d116e22d87568bdf17bc2fa8288815307b405481ee925b254c0f5492b8ad2227a494c3bf0e6a15da493c569022d0b0616082ae8b37165c2cd82828fdf1fbc1798390924b0a1405a809b11ab01d446888d501a1248e6808c8519e63264479889c924309b4250c4a104ad247e133876904a9247639a85890b49246e1df82870db9127647387350b12127248cc5890e05028e3e880a292271a3430c865c9223203c487c5dd072514b62968904921b02740f6438981f20e22480c26904a923663ad86f282d305a446c48ff83e624dc0fa438989f20e22313cb7304622dd2312c7850f0e14022e1c6270c4a2dcc5ba8b6b12b62d7a0b4c5c502d2170a343c90b0b4e26942d846858b2e166c182451182821442204c4090d0d0f1e2048684870b0e141e3434d869a2cba43cc2d716611a1e43c868687cb21e467443d587aa1d941f28c2290870f5460f472387aa3072203ccab080d118e231890684f709ec39189028d0703f434147ab8b12210a31ac2eb06861eaa302c90909361812004c87f0011167631a859c82cb040c0b248b787b61eaa430c903074a10fa3d9c49f116d0fae3c0886085670fac15945e58f661792268c61309a123f63c38785050523e643787a691ef23142d548f58e82241a479cca9080d08f611e839091e305f401ac06b006923b61358261122923a618285b291c721bc46fc51f0f29236e35487d48d6f1adc3d5827c91b31e9c14448618a56218216ac52b05a917262e4890a8c2f076430b48d784d207c244cc6a9113111f646488c508fa0f6448542d185a20c821d9c3b30d09233e467890891ab01bc03881f090f732540afc87b194a057a41cc83919f9234603c807f03e101d603a807b03e11e36348878c919f32341bd8c8e919b00a4013811f1206207c48245fd8bfa1012465c6dd132e1b6a461c41b02a2103245fc17502ee09f2420c84112050bce1798906823b1d1c08e812303c122f628f87230cad22e60638284916b2d7c29f8b6716f9206628f88189163126c04e81f6914b01140d5819a80131cfc00440b5843e02d2451c345091a1212450c903074a02c4481489f822e06ec27447af8ace1ad423947a58f5e1ecc141434b96e62dd429a86f7122d0ace1a582b305b61e923c7c4390f1d14365c1850d16be2d9a09bc7970f4e04dc14445818b022412259c4b30ee20a2244ec87919cd226e4b08366913323144534897828207b244ac77d0f75081613d81ec82c3044c1028160911b0e941a487408bcb166436740dd81b601d406e4455886a1152146c5e5051902160f6808503e1032606482848d831cdc360488980f601d40f542c7858e241a443c2a9150922162458616900f108c3a946a1891a0d8a341c45b0d41124e4008803122d0ece1d98682880b201c1d98404871b0e34249415f8766057a309c54b0c25135e3b284d6878f1d941e344658a960b342328b9287ab1d941ea462b8eca18aa1a6c54b06990ba62a582e885470b342a582a285af152c16b4355859a152c3b283548a63152c1668530886f152c1668436878b0b342a58765078a3152262c2cd0a961312440c2cd0a9611945c643c38a960b341e142cb8a960b3416542a98a960b3415443d38a960b341e98b688c3b002c30e4609871a182201bc38d006d18361c6860c89e70e3427944d5871a1352343c8070d0d1a164038684880f0ecc2034409876632bc204487b900e336a43cc80719b9172e40185ca857b0af4484458d8b1a1644182487582aa174a421c70d108521b614281e105720ff2432c17b02fa09f215bc28503c20adc1fe42d58b0e193416a48618b0e193432448598306061413e484b90c2219448b4165920a04142948164886310c468448438e6e192c381484181c224a406f483f818a0a1241ec65f132a19621d3c903074e010406d483196e608d45ba42e7899e239c24142e385c60b9c13e482b9212027424d8360904b242c35888c50b65208e1348482904324241d2801c903f2a6c2f68a989037132c21048198e36195a292c2cd0a960b2c2be81e68a1f149428782d48ee7126c3b94817865a30b440acc11183120466218c45065a30442f047518db2267c36b461b90de1d4228bc269098e120a005c54b0c36204458781ad0a2e002a408c34d001506b60d68afa900f33541f78cd68a972af40a58abe871b152c48342cd859a148c1c647658eca24221d9ccb319620ecc3ffc8051205145e17482d689fb16642b1854c8457145c27e822b0f2d05e60bc86bd88b210ca2cec59d0a561af23fcc90304da00fc06d47eb82ee046202fc05f003200d23f3c90301621da23f1c28305a61f7e2ce852b05a9)) (q (ReplayFast.packedGroup 6 0x1962220c76b12690bee22482fa870b12ec260891483cf221c3098b17137212fc0f388b5169610dc1c289890ae905e62208178887b10f40bc48d58bba1c1a3d0c51d10791afe09287a1061d12de0a3841b07f9018603088d485ff1cdc35f4279887212dc13c82fe8f23147c32c4317867a1e42043c08707f502fe18d80bf062d27961148744939f1cd44e749e3901e045a4f0c7350d622462335c19d0cd5045e08b84e88e870b0c20543e9816a0cd410e433385021d0a0d8c2c703610aae4da83e906660aac2e985de840b09ec10249df85860a124a1cc9512861e0a46ac0b511aa0a1248cc711123123de48586b111ed27760bf84cb0865276e163878a835f06bc48a4205925a08124ecc5dd113d1e0e677841d0f0520e6119822f0509030e41c8cfa817b02f406182fc91ab025c46a4061843e01824ebc51f10de25643ca4061828e01824eacb7d0771214e1f7885293a715a436e49c991a20a124e1cc470cc514c65378903120a2a14298881f118f177c29f8236905b20b43ca485d90f20a5c0d2480d877e1c5a39dc5690f9105960b282888b6f241c612832d13850db64ac836c892f2034463873b0b6d0ea642e85470c9a0c1217fc4970751028605082fe91df1df447788568dc31aa44b046a38e661a8c37049c78a7e15d24cbc10302c9263e143893e8e13210c6184407992e101a373c9c903491b8630f86e70e11135e4c786e087d330944838c1b09ae30b4608832d13690f061e083e88e131b844c7870892f32a6c2f78a98871b1bf44bc838c932b25e423d498b855212fa4bacc470fc5155663c85f0869f0d3c1a88254871b0d142aa401f99ca33c468184d5006e0f0400f83e883e3123404e81f0803f007c1c6841d19fd24c660884d6916b2d2c5a984d31169135e275886b184a178211bcb4b086e177c4c484d6845b2dcc5ba82370459168646285a0923b03f407a89748c9300540068930893b1c4424e4629839a1922111c0ff0d66088a288c3dd039214421eac62907a90c4e18983d48c5718a431543d1862618aa050c0a107a10f0605083c08cc7262c33148fd931631ca3f1c98b18e10d361a6899685af0b5c4cb43b9972e0ee23bfcb2d13291c9647e87e28c23167c3084683923a24121c4c0f5071118d607c86828c1709ec39245538aa6182a2c9c77f0b250f6e1ed863486830b1c1a0411f95362a644e3811e857f0d141d28740855f0afc15748818e6a045a26bc88109ad274639989cf8d461c0a4e6cc7919010596482810502c911961a2833a870b11941c249cb8f36269c3c9493f84ce24fa4ccc3a508461d024a0c1e709a500e6472877d101e00e2202c4d5071a1012435cc4513311c7e29f8b7c8b97234c435871f0b95010e17180428807100c4a083fc93930a6443c49c7800a17ba1aac47f06a9095645f8254938b0f9467949c3985a26d24e0c491082e0ff245ac8b502ba2df24dfc121023926f618282d30af526ee5ca83b893732cac4ca49b782ea24f209ec769027926d662189989367079c5aa49b18382142a2bcc1e709b9007e2bc801e935f306c61649a59886266463649a383f607da199cc39066630ea3abc7571331260e2e98005096522d65aa8b5f116a2d9c4c149a197220e124cfc1e716aa2d9a298ca6f12062414542881f0a61267624b89148a37146c3cb45e38d1a186432d435586aa0f142f1898d865a30421d4c3a909b1094e2f085e28113094c044825488b7239c22d49758a02176224ec6b1093925c635985cd8c4217324b3c51f10de06f2130c63710d2244a12dc28104c2096a28cc6910a3219623b2cb0f0ec925960e786b104ce09523b2c4c50ec920462c489048eef09fc12f4405806e15e420247658afa079a3abcc25120e306c61688108ba72dcc4b38b7482cb0a340b28529131a168a09ec13d0ba51bf648583450df91a9e0a885ce8c171a9c2ec454b8502095a202c0a1003e1dda1f6c60b003d0b364b88a5d12ca1d5c2028765059a152c1f68ca28a4b259452e85248bc725c42f1446594ba2594232466392e2198a0cec97103390a8e52e82a286ab29744b283548a6329744b28530886f29744b28436898b2974262488194ba259444043c394ba25941e142cb94ba0b2a154ca5d0551079e4b281e687a7259452e83d28c3b259430e400b92ca002c5a38b5c814325d4050401f92ea007a4ccc97118b1265e4b28b42932b25945a0498b92e231723a2c6e70e890f164b2897114ba30941e2498982ba2d7a4c1cb7f16961372475c98311d5261e434864110a9260e04e8908845b08b448a45758aea0e124c0c141125d25fe433881d10a922e603e8067117125f628e828892f7052449749759a8a23246a34971989e24241a48c508a1b2db4286496f8c462324206496b90de149a322c6450e6e1c0a4b4c5891209259e11a82310509259659b81cf167125864858489068a11ea0fac89d19e5050e0a181f48bbf177c26b495f8576122420141f5816a0a1404d81f48f4b0aec1fc45f995362a642fc85f7122d175614187a50ba9257652e8905150a207c165488794ba221a4adc723186125663bd87810505254e0a381ee92a317743a584da8b3b1dfc2ce4649898e24021cfc3b5073e0e4a243c2850572121a2c9c5930c9125161c28b7d1721250e0af8ce28b6316c42d9493f8382097203cc36300f20daa49ec1550271) (q (ReplayFast.packedGroup 6 0x241439a856913c51ffe2b4880f04511f3614487450ac21b8a3e0c7350ad206ea0acc90b095205623dfc32505860bf23d5c95910a91e9e4ac84208bd724142f5880b0b491806300890a8f4b27ac647479f829624ba3cec64112311e5645588bb0b911af63b68906887710ec35e41b383662452367c829060a13dc3674773893e122427e42b18a3e195a157c2b1055d1cb639683368d0724142ee85690d051d860a0887488a7266c32a441588a610541124749829605242734603868a180a38fc3a50ef11b264be86888a2f223448444d9839a145a138c27109b11ade0bb89208c03207430046898c6e1e343a646538afe000c08e4257877e1ccc12b4645919223140ac4607813a27b2300c8b309f9016e02d81e28b9b0c14485431d85720c741b045cb8a02231444f45c7917e0772240c865090111d60e784748aab09a43b4825c82bf057c2aa8c96821b15a4086447588ea16ca18fc90b132a0c7a2e2c3d903c70a140f081e28b4f239c182876e8a27144c3ce45a18076242a2b7c2750ee5156602e827c8aa315442ac854c8abb126c4c241938802258c25b41678326059c36c454f850614ac3644521898603621a6c34d16420b5c1748afb129e2c8a094c905120617b4094412b920a240c2f6812a889b21c4226404f9206148402740519206148447d805083e707cc48145158ffe079a0e3c1c711090f0e1e1871e8a130f0c3cf42ab8556241a1a7c973069d0a563d885a084371aac14a40ff81fe086a23cc2ef12fd0bfe2c482fe871b0e3448541599216056423c44fd9216171c4d485a689af1ef427e443d89ae1b7a098c2f1026110c645785ca823b04746464209893e082448489770f4910be29180da82e31dac0b842eb85d60bc43b582eb0eda22fc49e442d90de18dc2a34421903a27ba1fdc14907f5104e2a7855c87f7112c28443cf98ca17c21dbc98912150d7e14c857e868322b43e6433f88c6216a17bc90300b2018216ac27b0e220962150c7cf10160a82169c30b0a810a5647387aa847b0c1414786b6844b104c4a3840e843713e443782d284270e8c1ce874683c70ae420141958292126c496897a823b323c46787488237132c3a940d792120aec30240cb92060a0c4ac83810a2a1e9c14685c4802b005468482cf120d014e08e89bf0236078200ac9090f62005448187b91a12132c446875305f20bdc10984210e3a0e944308269013a1da4065877901b6016412f805301da01541db83c8802b1edc3da801504460a0c1f58904802b24243d887b9002a342416a8420802b1ed400a850107d6241200ac7b5002a1edc27c822501ae127448240d78f6234241df84cb032a027c28f886f12121ee410d82951052241404e8937012a180414e83910ade03b41ce835f09da09ec19f8847047a0a0424181e307ae035a19fc5390f2a0cfc3b083cf0681086e3da87b704360a0a16ac4cb1a1108f631085cd0ca61a2210dc3eb1209085610a821b0f3108963da87b7044a24141f58282844b34242658195002a0b1c48487b9052a02543008905093a15dc216860710b106563da87b709f200543e0890913521ee4112890510de0b4c414849b0d6606542e642258a3e21bc48382251a12132c177856e844b275c29c833f0ec20f3c1a04195832a052c3598739047a1b8c2398955044a07ba169c60f103108f635987390c421734239814b038224ba109cd09085e10c43a941f392120e9404989f710820d9c03e883e802b0b5400a8907077e13dc3db83050f6a140416985cd029618843d88d0912121ee448284ff12ae09fc10981ff051607cc27b87b7060a1ed4280862108d107ce2b583fb05de132c1cc83d709361af40f781f30f1e08f4111835f138100563d88d09099624243dc8015120627e43a942cf87ae132c177843c802b24243dc87b11a12132c4fc82d509ee1edc18287b50a020a741c883a3073a27ec00a87bf12a1005616985cd0296188468484cb13fa177416985cd02963424265800d002a1da404a8645085210b411183ff059e126c20a80a9122a0eec4834645801a00543b4857704be239c341890504f6264432249fd87f615dc473873308e6070412f827b0e0625a21fdcd0908522164216822309360fea4fdc62108d127e668482ef120d27de48483a501260d8a4c2c09b03dd144e4c28798836f06ac0db42d59a120b54177890685ab241448487b90f623424265875312061e0428982d493eb2424246834506c527ce4f9890a874f0e9c13e4987903a261a4f9c8f7135620924f8c27d10ca01ac0d3476f8c821dba33bcc870cee0ecc34b860901420fb426a8d0119e6227447989cd193527be4338320921b09a424681cd121927b60e6848d010906c63e481b10f8d27ae3e987db122d13f635a84fc859b3194166479f8e3e268235fcc9702bd140e114850287f70ad41fd432f865e0872106c86704190c3e35f879f061d0b8613e82e113d51a9635285cc93d7219401a489b9212226c1b2477596a62db43ba406f80de01cc1b249e985e61df414e49e78bba203c1ca46a7850a02d4353497f85e625fa38fc8870c262c5c4dc8b5507a61c7c0f346618a3e21dc330447b9216122c1ec847a938f1cd43aa47ff886e271a2aec55d0a990eae1d587fe8e77203c39d49898d6216ca115c22b051100e63fd87b1007122d60e588228aeb073c41141b7836e) (ReplayFast.packedGroup 6 0x19d2357c3b311e61a8634b81f50d33145c68083c10ceb13541f643e587ca1a62321c3e519e9187644e86988c1b227467a4609990e326a2facc850ce9170e6428c9a8a4b14942e1400b8016170a2a6c61d0b85145e6998608897334cc30643ed9a660fb2247c09f0a990eae1d584cf0fc20e52077c0ef091d08ae321822a8663008c4b3413d801e04f2021c00d00850cbe0098806852b1aa414a410d8d42242207bc331065d03d607a80f7021910ee1eb843a841322cc10443d38d3a0f4a138c4b904e10bd617a85f489a71a7426943dd8d5e145a0e1c3dd03851c7e26787ee8d832624483469d89a21d822cbc9050d3a242c2cb868508b5165e482869d12161aac47386c10b2e2424483871f09962234412471f8c82239c4b5876f0cfe11b44ac42e384d21c7a160c2e3058122c62be85088f871f9c458470f84d21c7c4bb469d898e241c15f890888f7073423d42a3854626e234dc101136916562cd89ce892b15fc34d869c8763159c3e14271887212541d8827082d3240c2ca864102d1143e3878916845721bc287822a9087261c421436d81fa0db2061c0c31336245a30bc4c70c2d15663b6855893a3192c4e849ed8202094a382c6ab0e0926fe5ba86f116e521ce015802910f10406080810303490426084810b03490a7e010802310f1049e48586ab024d02ee05d829e89d7304449884eb1085185e1ec8616901325043d0451b8ff61ef21d7c3af18d90c9658b8808824f239c30040c990e61962043c1270a350126484848908960aec1d0836b137e0b74043832501920124184483b99f633f4061883b0925185e1a284890c2d278e15e82bb0a2527764da884293a7190443788e710ad1a7634e857e852b22cc14a49bf8576122403c49898e121f5a40bcc19102d250e640894283673234647835f06f20dc40d9493d9366250234ec69d0f49244e14c8878902f226c4c447e3927a09f21b5c909057612241b547d792ea205c3f147a182ba2512253c51d0fad128e25384a3122916de2db893089df21dc489878d0f420a22243c45909dd100620084868d43027435049a990de146246fc01d10420eac46f89028c0b181448449a1983613aa4cec905101e167c39a8926929b09744a68258858309f421182c0933733ec41d8cfc90f321e4483499592161ed44124991930e198a4a9c41b02a2102a2bcc57d131615e210fc21f12a526263f18987984a30b218cc2fd12da0c622d3c9590b4d1176177845d13b91dfe0eb82528beb061402f449189222672268c4d113721dfc2fa84be8e3f027438f496392822514443895f82ba2462302c3a50c09253e4828a85103e1312404c9b9035a0aa23fbc8090fee1fd23ccc16f131d091e22c82248487090c1238798865f0cbc19c80b487d326ec49b432f865e0fa24a3c4bf0af124665af85788daf1ccc36b40c992be021c06442a9855226e43bf85f5131523f6463892c91f7187447d42a3918e0a8a3f1cc490fc5210e62488fc8cc73124331462d908618b244dc84318651c8e391862c87732dfc1dc488796fe26821a6c34d16ad1f7e1a68b5880170d3400542d785ae2d5a3cdc2d716b1149616b800a89a7149426944dd8a4a13723b0c52516a9134644384d08c27221c30942a98552134235cc89b0f3517562ea82828c7718ec35c4631929e242a2a7c8bf12310c7618e89088a2b166c2a743c3878614522d8c631128d166617787de8aa307344b145178b3215420e1c1c30ec1071e3d8851682db0f640e3413982da04e223ac5b1121503fe1f7847481f703ec07f45ed8bda03924c2c6950cb123ee2e188fa92ff1a1422d48fb91f60c4a4bec63710ab21bc472877d10a925de3698656918f0aa4309471596be14fc42d44ef87ae23e20c6c7330319139613384ee8273054c09c41d7886e231a053c6270ca5001e38a8006811f023c053834703ae1742255c4ab09c9025e014802104d202d404b81c10a9125ce38c8006910324142cd888092cf051c05a88b08ae3241c17785708e5725643954963839e1f52435c09d125d17863dc890a8677004c006842306750f9e24684c307ce12121d7c86b184a178206bc909075e035a4abc7390c4213fa4aac90b0f6e27ca4a8c905101e0dd249ec093104112be4848095095d114e229865a8f370d9c1b283ab057a1e6a48cc76b127a09f235cc6b90e6e2462480c4cb1201253e46285010b6513361e084cd0141251e310846c8fd30bcc3f48396860721a41814937984a241c316862f131a1c8a3efc2f313dd0cc6198832e8f0f23144e9464d8c9a1e1c3ef492d961e15f444248fb8eea26ea228c8670eb611422ddc5bb0a99095613382548f7b0eac3a045518f7a154217fc53305fd1d963b284dc86bf0d7c08e47a58f4a323247cc2c308320892316c62d184a30c225fc887097d221658b89b88b8b024c2e84025805200ac01284890b89080610081fb034d21d61ec861684ff09fc145891490e307041348258876f242c47383b68eb3147c47c41698efa21bc0b4443b85be10ea086c0f9120a1ce4392880f021917563b187590ba91d4639c85690ea1216e5b58b808f2321bc3c8473f81460a22398c7310e7e245a0ecc77d13dd056648581d902b10dd6482873906e905a648187fb0a3e259c38981688c7f18fc4f0472d91ce261a382c7050e5919de6998cef0ced211e473890a9033))))) (q (q (q (ReplayFast.packedGroup 6 0x94c05385de88ff184c5a582d700ce1dd42928b5302ba2d7c5b3855d07720f54481893718ca06744848905007232846128a85083a34246708b0f0afa12745c488870d8233bc0988c6d08fe1d5c616853118322bec3088c108d1f1acc4ab43c59696094c439829f10f2174c1e2450b8c6e1c643478790886f25d43eb8873053e174c4a2425f89360a7432483db05e21da412a415d82ba240c01c890482bb05740b6890882bb32840ae89031a1233844838a6f0c262d2c16b80670eea2c3c20e890918ca0f6c4828a85103e309421b849b0382099c324850b117e07fc12f443795f615f424e84d3086e0f0c5c489d50bbe1c243eb88fb126e1d5c1968c6d19de04c21e3cb0f078d1576537855d12050916339887b0766091223fcb4b14de240c4da82ab02121d9423f88cd12250f1646683c48c2b29bc4a789028c23126c30a45a78c96218c43e88ee8b2f15f4373877e865b270c4c8832d1029165639b88e70f3a1aec31d83eb0b4d15764828a85103e1d922aac9d512be0ee21e3cafb0afa251a1aec78d06b9007e4e2801e8387060c0e1424599c6091201bc8f319c219cc43d83c7006d1366670841d0c3a33bc0fa8d0118f2184224ac5010fa90886110855c8893338420e88c087cb0c1431843e390f6271420e8698876315fc24a835d8c320c0a19ac4a307cd091632181b387ca06ca0f1c3a106760e441a18254803f33bc00f41ab905e20b20d4c5f519020ecc30488f30c3a145c05083ed09aa34043068ce310f61afc2ca835e834f099c1ae403799c2338c321878909aa0fb401b84cc82db0d140b6416f92120d1c257416b8bea319409886af18da1a2c4da829f06bd054e3248254814f26fc0534139898e11ea098cc790bea320430486ae80cf184c49640358b2e019c01a816f131d0266437832080cf24240338099120e00d409883db120a15a426c890b118a1aa42cb826d02de155409c86ed123504e60a485db0ed207da033c907006a019c3be84d91216231416781aa80cf00d426c890b0d52241c46286a10c0205ac38f882907de2424230816f02620f6c1678067058e0b0c0d4828500ca04e426c890b118a0bcc0d541398fde10b43c0895909ee0a4c1d8827d0bba04e40a9829d048a069a033c4d912161aa4462816b1212019c032849b03c506ae3f7842c80cf24241ed8131074a1184136816f09b2242c18c83e30356011419a833900ce0394049827d02a604fc20781a7114a105c224833287c724240f0828503c6103c06383e302a61ee43f1416b82d61bb43a588ca8e3f1a84483803509b2242c16788c508ea16c40ab46a19212241c26c890b0b2e00d40b784cf11ca077409881c9133119e6684868b11e605ea30dc44f07d60c122bac90b118a13dc23a417b99de338420e86a0806b15d43c0877b09b2242c484817b006a0fbc31887b7116d12ae1dd84c1095515d60bd803509b2242c1f788c508ea0f5c3db87b50c3500d6483859709b2242c47284cf12120e943a08343068e21942ba871f006915d62cb84d91216133c4728909120e15d4446870f118a24142b486789183338c68086d18f0612e427983ed0999195638d87908ca3242c46286551215152e2fa83b30d2e34242e1851718da02841f684d51a0207d4479868b191a323c46787dd0dce26d46128c2c82f7165c0bd854b050e119a004c8c10011152e26c8909121623143288829104e26b42cb817b0da200340098293068e024c27c89591042241c46d84cb08ba0bbc0e3854b13320e6c48283bb076a1cec1bc878e91b721bc26c890b118a1fbc42b46d189b2242c3288909120e0f6c41486d109ee0a3c288827c8da313644858651121221bc46286a9104e1c3c36886790ace13e233cc6cd0dba19e436d489d89aa0d7c49147ef8fde2412328c909113a194414988b790de136448586a9118a13f423a87b509f21b4244ec6510b2e133c45a474f90de2564190465189b2242c32888e50f62231423a465192122274267890710de144432841578f6e1ed44ac861a806b11840ab828710de27c43b6827d006a148c31b86950e9d227643784d912161aa446284fd08ea1edc3da84f90da1152e132854a8fdf19fc3a8465189b224242cb888d074a05ec3b683930bba19442bb474d84521b2238fc1d51269195647287b108e91946482856912161aa4462891b077e1c3c32886c70d8619521d8c8c5076105ee0bd818109b2242c3d889090e1e21bc368470f91b6242a368c6d10e1d11a61f680a082f71d34483877b09b2242c3c086ad05e605f40bd818102fe242421183a50e3e22dc432829312b20c14234867f0af51d36437818102fe1364485854702fa05ec4848423074a241c3a0823f07b6219404987790ce21d3200fc69f003d1f8640789268ec3342426a47218f1e117236bc53d0db5195608781150ca919464f2891a8c23250c202437386de0dcc48a459593da17c226cc59709b110f635588c50e6a15a441288f70dba209c41486cb0d86165432886ce883710f4390841b12dd165e3b085970c22241233acc790b8506ce28b8674835f06cc00181ae8547199c36b41ad855206b415147619216131c484890b07b207344b0401d921202641bd801c8d331a7c34c437187da0f0201bc037083a18720d7cc8d191e04741bc8371035d170e2fa8c810766170c34b88f30a2e07d433ac0a11a02) (ReplayFast.packedGroup 6 0x31945c48a6f0c262d2c16b881f150a06b43ba89bb05961b0457d84d312120f6c0ae8c1107a224dc0ce849b19c2133c01e8c790bea0ecc05f85dd0352072c2b584830ada09ac09883bf050e2d7c05784dd01720aac1e68c6d19021824479822f12061414054890708c211340a780cf09fe0c6444789da845f10041ec817a826302a4484890707b6133c6328905120600e465080bd1a1200f405f85dd0352072c24183470a3602541498c79184a3044537881f150a2e241658c19185a184c5a582d7035a1dd44dd86c110de05741e88937033a256c20e8ce10aee060445e814b045a0f646778130845b078424d83fd10da0af410f868f13ad06a66708a6f0c262d2c0ae8c1117120f4416b80a91206207c54281ad0eea26ec49b819d184a0b2c3608c790bea0ecc2678afb09a621942bb83bf050e2d7c2b487a309ba0aac6368c810c1223cc0d484cf112605ea0d4c67d08e5053e33e80a8817f241c437851f0a2224241ed849b08c20a744f480bf05e21db414c802b028e108c3b480950ad607bc28d87410906087c11788e3073a09ec0578637057a02cc389836506fe137c1be403d899e02f468489050152241c4818c25182229bc40f8a8517120b2c60c8c2d18ca184c5a582d7035a1dd44dd86c10a3e144448483db02ba0f4449b819d0a5a01ac211827d0ed2146c04a856b090615b413d84ed007a177428283bf034215da01ec4cf0a36234c46e8039194221bc28f89090936319420e8ce1053a27a418688e30f2e30e415e84f1136a31b463c8c810bea18241d988f30c3a053c1ec851707820fb426a8d010c1a338c43d8c8f023a0d7c3ed8249028e179c185803d03de1cbc3778972829f00e465084b7023a136205ec9050152241c4818039194230946328b8914de184c5a582d7103e2a140d6877513760b2c3608afb09a624240ae8c1107a224dc0ce849b083a33841eb82ef099611740bf829d0aee115421c8c790bba0ed41dd83bf050e0a042fa822d06662d7c1d98569118a1e8c26e852d0556177c6368c810c1223cc30e81a9120e0bbc1eb886f0a3e07844278851062e21bc28f81e1120e118415e80bd07ee238c14288390a5e053c4c285ce862f0ff425b814b050a195c161852f0ae20c5c3d641a986a206a400a87c906f2323443d8ce30c8611221a8c1cd068a0cd205fc909120e0a1416180bf06320bcc178876d062e031c21180950d7105a6481871102d10b2e5a58afb09a22d4c1658350879f1edc48e4351969615f44b1416b88560d44240413182621a6c0b543c3982230944838c8d191e233c3ee8596859b16dc2be8236814f30446128907169617f46468c8f119e1f742be86e7014e0b321aacc110afa08865428c25120e14c41aa40298052009c010849b044224940a588bc855730944438411055508fe5a589410aa9057616b8524815305740548903120a0cb42ca8907047e242424d83c3054a24fc0ff89b0878702a40ae8c2514de184c5a582d700ce1dd44818905065a16545c489bb18ca2d4c11f857d161e2bec25f88090d8223ec49b819d099e33bc263881f1a1210746708039194219d46368757046e2a12196c4c712150a9624d83db054908fe05483c3049608fc327815d099e241448183eb10de0cb425a81490a0215a434784f705060e042ed848f03d90f0e0ae80a9099e241448183eb120e18dc43784b5098e0cb409ec2670292140439c85690d1e13fc462828309ee0e0431185db119616cc149848f12120fbc0f681eb07b604f43b4823504621db402f886c865b241c3098b4b05ae019c481815d120a16545c488fb01521dd44dd893716a62d7c5b383c7110e3094384832d15f6133c677857d1a1210746708b0f007232842638c65086e19d463687570a610a9632488be84270c843c0863082bb132c054c9090c4e0574483845912120f5c23d82ef10de0b3c1ed89030a3e241424d86370a160f0c0e081c3053a11fc2ee83b507761e443a480090d260a940c2842910b2108c1ff80950e8202a410943c3920a240c1f58909120e11ec1ed815d05de1a3c27b83c30306061442c842508460a4c14e851b050617742ae43c399c211ec6508a6f1696240c482881f161e241c0ae89090afa0b3c57d8a850786184c16b80670eea0f4c30a8555093a2e2411b8c1b11361d5c421852507aa18b44c88c790bea0ecc6128b5f05de0f5c20e8459087611542198c1108720d546378c810c1223cc30e829d076a0f3c0e6834501120cd2313c90b08cb07341c642a58e92070424d890308aa10cc21c821d08ca23fc04f82a511d915764eb81e50f1511ee4848903120a00e4485834508f50f3e6778ce111e607d41e78448880b33bc6708c6f1902182447981f51a0210143c18ce3079f0f3c35f44f1857a027c1b2447f8382126c27882d510b202542b581fb08c90a96152849309d904c6421876702610f162c486b113b20e3a1aacb4b14de240c12983c502120a643138354819314dc064891682bb057448581cd071a2422232c1ef0a9209ec3a4415d9a1233844838b4b00ce2d4c30982d70eea1494481815d16be2d9c20e89050aba30941dc83d5126e00e4650890918ca067423f8c79093a2e2467788870d8217d41d986970d420b7423246a19822306461682ab18da320430488f309b207d46468c8f119e34043ee84050dce1e0c67186bf0be2)) (q (ReplayFast.packedGroup 6 0x17d41d980551a12013c40f806508c2107418d82f305e21db4149856b0042131c1c18cef02de1a5c15e851711c6028440183ed09aa34040fa88f30d16142c1d4887d10fe1e92010c909120e0f6c3b480a90a22108c00d806519c23284632829f184a29bc3098b4b02ba30445c483d10c5e06744818c7905ae2bec26887751376256c4ba85f50766008400185770a361d042208089150a0a443ac83a3073a2d7c05784d30966137405c80b30556177c02b812d18da094c028812b190217c40418609080e06d40d784d880d72014257405585de132c14e404f8152241c43789030a3e242400d8905007214441ed80650006126c23084cf009e01540c082a502fa252c43284230ed20b5404a856b0a361d0417384ed056206f432c856d073a052c0c381ef00d627a42ee83bb09b60b1c18c833d0672272c47680d509e101ae43786710a8d015626780a9120e21bc481851f120a144448483db003600842308577077e0a1c14080550bba0ed44b6805d0f46108c13e8769123e146c149856b05ce02bc13d80b90166015c0968051025601ac19e872b0cfa1acc27f406b920e019418c8083058e06dc3c587b509f1015600d829f18ca30946088b8914de184c5a582d70152240c482881f120e2a140d687751376256c4ba85111212133c2bb828716be2d4c5b38039009e3424650815d07a218bc0ce8003083a33844f4825f053a2bec17884dd08460aac1d58c6d18f21d6464085f5096618241d985df11e6094c30e8404809f133c437851107b60f5c177845d059e10a417a8851109e0a7422a84390aee108c3b483b50666146c17388e3117a0af40a589c080372424054801b0576015448583d9074227d40b7809b120e0b7415d849b08c2064c15b8285009e050403582c080ab242400d82bb120e241424d80a908c2144416e83db074205bc170827d00d601bc03c834906020152037c0a91212241c1ed851100360aec1d0816f04fa01ac17082dd093611840f08907060e0c041fc82fd028e277a02ac31b05fa1774163878a809f241c3df8284807b1ec4462873a8037242400d890b07b2073419689608037006c482849d120500a601586950d4d006e4848099121200f404d80a9120a126c00d81490f32099c4bd81eb039e15a446282351195006e48280a9120600e4650803d18ca29bc3098b4b02ba30445c483d105ae207c54281ad0eea26ec49b819d121210746128ce115f60b2c43784d30d8200a448280a9120e240c01c8ca1121200f404d851107b63194267806f001a0bc40be88f1053a15dc02785dd076a0eec143828100aa06a400d812f1a1200542b488c5015a04a41eb845d0f921e3c1bd823301a101be43789090136126c211827d0ed215ac04682e700de01cc0a582bd11be213445e4029810e132c2638d0919de19d463682ab09ba2d7c31b8028810f33846508c6514de184c5a5815d18222e241e882d70152240c482881f150a06b43ba89bb126e067401e88cf184a0b2c360867307662bec26989070a2224241ed849b18f21a2c47980bd001a0bc40be88f1053a15dc02783b507760a1c140805516be006c09784dd015a04a41558c6d010e02fc1eb8720817f342426c40bd90de2424211827d0ed2146c149856b011a120c037814b057a22f431e89d68133242c0e6832d071900a60e08028810f026c119837701a100f60548909120e240c482803d0f320a9401c8087099e131c48383db0a22126c324827d0eda23c414782a5059e066420083ef01321dec09e40878ad2097c4b289290bba11cc33e8504807b30946088a6f1206241440f8a8517120b2c60c8c2d18ca184c5a582d7015206b43ba89bb0d8205741e88937033a10746708039194202f4684803d18f217d41d98087098e33bc34b85c30a2e31b405089b507da040444e4087819e242424d80a9120e11840a781cb068e0254043821f050a0b0c15c8319018e0d92043c0a91212241c0a781cb090609ec2b5856d12060d1c28d80950526241401c80cf017e177463c803d017a32846128c65171229bc3098b4b05ae207c54281ad0eea26ec16586c115f6134c437851f02ba30441e88937033a2d7c46284dd055631b4640860911e6058c1df8505022214f409d89590196275c043819e82c72314054848304f634244818039194221bc28f849b083a33842bb8181096a22f40de80cb0296065c09d81ef045a1b6c11883d902f5044643789030a3e04c40b184f50b0e04440e2822a82f70474122414f920e240c05489050072033c05f896d0bba33846508c6514de184c5a5815d18222e241e882d7103e2a140d68775137624dc0ce8c2505961b0463c85f5076600f405e8d0915f6134c288890907b609f4432828f0aee0efc1438b5f09ba0aac6368c810c1223cc0bd89050152241c4818039019e24241ed88650aee0efc05f85dd029e1e8a0bdc13109c205ea098c7af09fe0c14359850102ae1572067c03d017a24140548907120600e46508c25182229bc40f8a8517120b2c60c8c650c262d2c16b81ad0eea26ec360815d07a224dc0ce841d19c231e406784c719de152a067c9030152241c484851107b601ac13e856b0ada14b406785dd0a0a0efc0d08576819f24240548511120e01ac48183db120a09f4149852d007a02f443789e907120c14190403d817a342448280a9120e240c01c8ca1184a) (q (ReplayFast.packedGroup 6 0x1c6c38980ac803f02fc43789030a3e007c38d808d0172222c44989050ad202f40e286d6817b240c00f80b9011a02fc44889050aa6242424488e5068a03ec4ac886f11ba10c444588930992031c39780bd100a033e3a089068197090c10a815a817b256443789030a3e1c6c4718797017a02b406587a913d607940ad40c78ad2240c28f86dd061e1e5c40288f4817f007c04680b91126241426480bf101a240c1f589491122154c347878705061bb4000848b117e05240fb8095121102fe04684c909c902b6481851f0e361d6405640bd9206238c27887ca8173242404684c9071902de1d1826f05f5026e2b086e911950236483809b12120d14261808d09520362046c905003e023404d89030e721aa4347878701670fac30d84f711321b1c36182cf0c6e1262046c08d1211026e48486170136007c31b80a9120902b6144855709d902a639c86a9120610c4227861b07d6255c3c389590af613dc37586e510be21fc44c8493024a1b0c36582a10b821d1204dc4c712120d14244831e813303ec43787aa811b131c1c6401f898e007a044c5fb02bd021e4e6860880d731e42fa401f921205b44848907071a240c00a801f010e1ac4473881d068a219c32589ef0e66204428d89e9120a1c0c2ee86830ad2271c2da88c500d60a32043c01f1206241c177834507ce23241c68733120a15a41f580390d1e13dc1e240838de21bd203cc68d0c3218cc330401f9212007c03c82a5120d01e6272801e80e724144078706803f131c484801f071901be2bf87a90f4901ae3ae87c50f2501960a583bc80af140427b841280772bec1aa401f803e00544818057003e0054481890507be130c0328223120a21dc28f87fb0efa167448486f311b206ac280803b0506180c41b8833123a158c46484e7016e1f944534065920e242426183df0c060d140bf845d05de10d421c8399093a096c2514057920a165402b89050b2a131c28f8637120e1ce4241806504f613fc333883c803f240c48284c700de328400f8903120a0054483806b098e147c11182ef07d624241ed885909c20a4c039401f8b2a24245c48c7902da2d7c00f407388a20a0a037c903002a01ac31c881d0a3e1fec484820d11ca25f42288345106e20cc44a8521077a24cc33685930a0101ae263806b09520054481851f120e24141f584c70e72088c27b856900ca241c481803908de232400a88770a3e18dc2f184c70f0e0da43de84ed1352061c0b987c70a7213ba035c90907b2180a00fccef14de2bec5878a850afa240c482881f03ce2d2c2688b530c260b5c3ba84bf047e304460c889b03ae13ac498822118de3204304815d0c561c8c4c885f511e610246848c650be2029c35f801e80cb24141f5881d112614042cc84e108a1015e24584c702d621d2028c6bb0f6e16ca027c1ff041623fa01bcb4b15f613445a9857d12c5006e16e83db067609f200ac0a9120e118400d8065002a0cac01b890905760e840b788650a22156201bc907058a0b6c17e4015802a242c4848345004304e44854015802a02a400d89031212241c1ed84610a220084152824d0482219425880950f3d008628f871110de19040db8065093615640e58649012a15ac25886590ada052c0f782010d6223141514015920602a4484801b120a00e4650881f18ca0a7c6128a6f0c262d2c0ae8c1117120f44317819d0a22241c1ed8003083a338416b886f009e31e400a8181054a05fc0be894b15f63424211876909a21dd44dd895b12ea17d41d98a850596306461689b518da320430488f3006e008464784d88043240c28f851b05aa13b40de8186802b240c054801b0a22241c0278909120a00e4650881f18ca0a7c6128a6f0c262d2c0ae8c1117120f44317819d07b6126c20e8ce105ae15640068293039619241a3856b15f601442b684d10bba1dd454289bb059630643608c2d136a31b400a833d00ae342401b890300ae21bc28f85770a36110424183bf0e5609ec282813b022100566128c65171229bc3098b4b05ae242424d80a9120e006c1ed85110ab2192457d84d10eea26ec4818905103e014454282cb0d820a7c6088c19185a26d46368c79190218244b683bb076a17742b5856d068e072c0278039194205741e8862f033a0194230841d19c20c6416384db002a342401b80a9120e2424632801b053e30945378613169605746088b8907a218bc0ce8905120600e465085110a3e21bc1ed8559001a072c1a3849b0c9201442ee83b5077625b416b8afb09a21dd44dd881f150a0b2c3608c79183230b44da8c6d19021824032846106320b1c2b5856d09b600546848293009e15dc28d8441090600841df827b0f02256409d813080af21bc28f84cb02e215dc28d8483077e1cac13d86b3027613fa01bc4c70ced00561eb84cb08ba115404484390f1e0cd41bc878b191a005401b40518152241c43789030a3e144400d890900a20cf402b82f305e21db43cb89e3084601aa02bc01b053e31946128c11171229bc3098b4b05ae2bec26887751376256c4ba8b53120e2424481890500720154684804f194205741e8862f033a15f420e8ce1053a131c677867518da26d46168c1912c62572028cce1120602a4484801b120a00e46508c65053e30943098b4b02ba30445c483d10c5e0674288890710de31e416b8afb09a21dd44dd895b12ea) (ReplayFast.packedGroup 6 0x22fc2ee8042811318dc00a89030e361b4c24c4073899e1ee41c84055971229bc309805516960b5c5428903120a207c0468775137623ec2b48909003e0e8416e8c651216231401b84cf19de234c46e88e5194231e40398afb059618b40ce87390afa18dc61286c10bea0e4419d829d0f720d0c2ee87c904521e8c29483b10d1623cc20480890c6e2194337867d0aee0c0c14380a281132c3c0eb875718da32041f18d0910b210ea03cc7390f7213dc1cb852b075901ce01b890b11ca2414484801f07420b7426789030e720e4419d829d03c60d0c2ee81c9117e1da4021c7a30a5a010a02ac90b1166242400f83a105ba00dc26788e50e1e1ee41c8403b8a560dd201bc055006e00ec00a4055920600dc0448909120e01e400a8073014e177402a40a79216088c48285690e7223144348637103a00243d185290a5613dc318868700d61e2c11487c9115a1b540f484fb10fa14ec1a0830312e6186439f4089806e005401d890b118a007c483890900e6240c01b80150112029c2ee8054814f21a431b89050ad21ce448588c50d1e20743d185290a5613dc318878b04521f240f484fb0a7619ec18180a382ce15ca044c4cb011202f440d87b901fd01ce4818037002a01cc482890b101e00242c587b1103a1ce42b480f50d0e18c42d285eb115203f43c285e910960b42039c037002a028c481890b00f218dc482858b101e1ec446287390ffe265c039835d09d1028e482890b101e0024481858b0f62207434788c50e7215a407a868700d616942f588a9039e1ad431285e90baa1fd4425828d0a5e0c8405e8260806f240c01b8904812b1514191408d835a019a044c2df02f101e60e080bc806f242c1f5861b0165007e00f81cd003e070448580371206007c0e7890507d6255c39c84f70f0e1b343874057903a02e201bc015003e073c0e6890b118a00dc3d8805680d7242c03585b2806f241c00a8867003e0734485881d0392072c3b681c1118a073c48189050e720fac2b4868f0eaa13dc2d984cf121201e42c28381053a25643ad86350bba144c3b1803680f324142b48739121623144ec829c80af242c472881d0b6500de3af81350511007e00f803700ae242c48186ab0e1a239c32589d10b2216342ba84fd0da61a9202bc057003e242c00a803711ce00ea02bc03700ae241c167816880ef242c2d8857480df0d7c345405780ae240c01b8905002a007c10d890a80af241c481801f121600dc3888079120a162439b89971212132c177829d11aa0a2447383eb0c760bfc27b877b0ec618d201bc01f121600dc481805680d726ac2d540578072241201dc90b103a030a01bccef1822028c03b8b8912062bec537895d150a00dc60c80950c262d2c16b84d10eea26ec44d815d07a21c8c4c88905103e15a400f890b118a328400a88770a3e319440b806b044615f439c83eb0a1618dc27b85e318f2022446e884f11a6211404680cb00ae1d6c31a8513058e01bc34588f308121a5c01d890708b2132c00a817f07ae11741fa85770346103a01dcb0f059a08dc01d8c6d16be32046778c25120e242c608875b0c6a144c16381b900de0a2443d8297138a340425c84cd07da13cc67f8cf119ca17f41eb85f1048e094c14f81e080af241439c838100ae0592044c90b044613dc31b881d0a3e1a1c31888a908a21dec3dd885f10fe124a01dc90315f629bc4ae8a85006e30443098b4b05ae13443ba89bb18ca205c482881f18320b346368087113605741e88723132201ac479840919de00ec04485f1138a029c20e869f1a0233943684095814601dc5c4890315f629bc4ae8a85006e30443098b4b05ae13443ba89bb003e005463288171832226c0ae83d10e4626444828ca1121631e40638b0f04460fac27b80d1099e0252063c0a3002a007c485881d018e133c06140c7814601dc481801f002a242c40e890510ee088c1f5863709ee120c13d88bd0f2220d4338836d0929030e111815701a10256677890300d63194684881f169629bc166841d18da021c64088f30812031c1f183c30111015e02b8282811b2414061883b011a17aa03bc907017a24240518267002a007c4858903120a052449783db054a23fc03b809504ba029407d854f03f207f4175828b00be12840a181e109760ae4161840b01ee115c06c40fb84ce0524497809f09361a3c1e787a7099e054a06cc37305b10346433890b103a10843bd8212818f271434c84cf036502f626581a68153242c18286508147007c48580a31206186c48240a3803e028c26784cb015102ce48586a9118a15a439c857509fa191c31086a5015b1b1c37140a99216231423a87b7017d028e48389030152147c38d801f121610c428580fb0c6e21bc19486550d26241422783eb12b213dc056880109c6032c23a86c9051a23742ab855f0146124c37c8582815302a448483db0e2e099c05e82548153007c48580a9101a031c48240a98b62240c28f86a9118a026c218863710de195434486930152241439c8787054202cc46e81248153241435488c50136240c28f886f0d1218dc28584310e361ce43c380a905421bac46e80c8818f007c48589030d520fac347878709ee1b3438740bf8b621d3a05ec149093611ac04a89a2817323940ec408d88a20e0200fc01f011a239c264890907b2258200fc01f0c2e2422056c86f1206)))) (q (q (ReplayFast.packedGroup 6 0x840ed848511921a8c482859f103100860148489004a241c15f8021003a0e6c2ee8905133a1a8c23e859f09d1009630b802880431ccc00ec029039a0074014808d04da0d3c010401d803a241c014808d00de242200ec905120e00a448482bf052a0f6404680250d52071c4628489074a026c136811b0e721d442b48129007a1e1c3118111003a1bb400181e1050a016c20681450b9e11c40c581dc80df071c15f88e50efa022a014c9050052040c485402980de02dc0148904816f24144858907038e01bc3bd87810d5a02dc483806f0efa023449086b702ea266448440b78faa1ce436687868053049c4858907038e239c325821b013e24244d3877d120e03f40468077059e0bcc13683a50ea627a407d8343100e022445f803f00be04643fc80e301ba0c54188835906ae0d6c02982d908060a141f7802901c101ce4138829060a1c941f5842e80df01cc4858907038e01bc04f890480df0234484890b120e071c46283a504da02dc04680731216241c0e386a90faa19444138829059e01bc48240b78e820d0c1a388bf0b8e095c0e48092813f242c47388251052209c2cd80b681270e943a0834713321db401f81190726241429685dd0ad2163c3d1822901dd01be03788e5115e1aa439c87d90f0e1fdc09286cb10fa218c2f283a880e724244858907011a09b41d2809f1216241c0e3808d11ca0b3c04586ab0b4e01cc0498904813f1d041a18347117e1284167809f1209024e355864b11ca002439b87050b3e0cdc3fb850e81170f6c03b82cf01fa02241d2826d12421adc32788bf08461dac482808f0116024c12c89e7127208440fd884100b2083c06d8053031e062420685cf10a60a142318742823711dc1a740ef8bde038a00fc66b003d0236077808d07b207344b0890881df242c046c08d02062412070c8c312a60fbc19f408d811a2422064c86f0bad0236482890701de0afc44680c9006a2c3c57d82e9125a242c004870f1166338461288ab115e3194650886f094e15fc63c800b0fbe18dc2be8afb150a262c05c811b0bba202c14e89e90a6e0b74216809f0caa304443e8b8914e217e44dd8509011a038208dca85121600242b487390e1e22cc6708c25115622bc63288c50d5221bc253857f0a7e31e431b857d15f61f2411481170d9225e43e687d10322188429b867b0caa10b4538877b07a6166c4ea8b8907aa24dc4a2866b01c103be48280ef02361ec4079411b81de0d14437861707b2122409987ff0d92026c0e786e081df241c4858651118a071c09f890481932424064846501dd03ce3f680f28193242448381c7118a03bc31b82bf00de050415380c9120903be43784a7120e0bbc48588c5038e24241d280ef120e242c0e388c50ca204fc48240ef872624142ee87390ad208a409781c101dd03861d986c10cf1027e4bf88e70edd001e48483a510520a9c43788e50c6e167401c87d9027e1ab43fb86cf1176245c29b87310886027c32e86590d8a148c00385f701c103be177839f01fa046c07d834310b20f5c13884550286245425280fd0e8e0f5c077840d0272055417a8422828709943bb40ef922a089c1bb80ee8283185c484413f90de203c2ce830507ba15943a640f587da107407a4103918a1aa42b48102827b1d7c283413b8bde10fa063c66b102e02f61d9868b11e600de677841d006d021e4ba808680372774063801b017904e6206824702a2277a098c5a909cd04be35487450f0d04b657d85788257262c067410b8296139a043c0c7134a021c05e4109920e0404084885d034a1d1420d406780ce2c3c262857d133d041e48289510d1e1f62081c10b020e040c39c8110825323143ff40f78e720b22064c6a901361ce42b4880f0f0e1ffc28386e50dd60c3c3c685290a3a15042f983270192264c1c54029919211d2005c7df0015009e07b87de8047051c013802303c200a2067c93d0f422464443401b8036021a01dc03b1209007e1d9801e817b0ecc4798036809326841d7403783ea187406c80f508d1007e345869711e603640fa80f506e1006e63289a4802b242400d801f002a130c17280490676241c1598036809302f448280391205005600d83d9003e241c00d84c712120d141d080bd120a240c39c8015003e242400d8907098e0d141d0874100ae02f200ac015009212241b588750d521d5438d863710de146426f803d019d04463a282890c3e1b8a079c905101e12241ec8159039a241439c8569063e19141a487510c3e045a063cc79018d02f600d8909017a1192078c93d0aa902f6263801a811b184c046879b0a4a02f431589bb0e46030c45888168053008c013802881df03cc07880ee81fb117c14584aa81f7003419740f791fa231c19240f59a021d8206ccd090a2d031e33185f4818706742fa40bd8d3a143205cc9b30a1902de21e890a81670f9448540a7892a242a015c02b06610146028890a81471f84482406f91c201ba044c4bb016d01de0ea89b68013204c004406f90fe125a02ac06f11e5006e485801b11ce015400a801b1206241448589f312aa1ed431f40558036015448140738f2a242a02ac90b11ce1c344e885910b1a01da00dc01b120d010e61286c0806f216421d401b921600dc267801f1212015400a88e505ba0e84482873900e61c3c044801f05ba0f6c481844b041204fc19d829d0036) (ReplayFast.packedGroup 6 0x24e4468092815302a41b1407782ba01dc485415d84d2001c303401d803a0052070c00701c1025e04b801480cf001c033415b827612b2058c0b11205050e0e0814282b309a40724157874a005204cc0150132242a01ec007007905560a287e882a704ec1db4151800e235a040c1cb0ba1002600489068017002c4834031920a0d140a2849b0a9207ac0e780810246108c48183a501b600c40a881c10a91054609d813f0e6a15a444f824f1221048e42386410245053e3ba88fb07d105361a1890880c312440304097812e089209fc13b027d05161a985e082832164480413f82320eda003c007002904f6003801481b30364485408b8116242a064c0c9121501fe03f890a808f011c48540bf817e242a057c0af121502b6056890a80e301c4485407980f2242a09dc8c5121501ce039890a805300a4485405780ae242a09cc787121504d6396890a8267274c485412f92fa242a096c855121503fe07f890a8257172c4854129847a242a093c9c7121500e601c890a824b11e4485412393c2242a08fc8eb1215046e111890a82331a14485411585ce242a088c78b1215043e27f890a821b109c485410987e6242a081c4b51215040627a890a81eb13dc48540f38a02242a078c827121503be40e890a81d3234c48540e791ba242a071c829121503861498563091e019a06ec49b10d9036600a865301322422042c0851391034e495890481171ac446287b1120a167c04540c9918a098c01540a9810a02a2056c905101e041c46285010e7214a40564097800e025c0f0408b920a1f0440c404581161c0400382691212027404581cf0a9224040c2894d0996208c48381830846132c17783db073621641dd80450ad5031e299890a8117022c4628019121503162118048818723a4485408b8032242c3f687f30b6620a441387d9120901fe484809d04d2022c3dc81c70c0a2084435849b00de0ae412581eb05e2017c03f8099050901e63d8822300f101be1348909009201ba05fc9bd0f0210b2038c0710d62063205ec8e5121502ee462890a81731ec448540b7839a18c2057c8c50a0216aa056c7b10ad204f2054c36700b2234441f40a584d217b406d40718e521452023c8e70969011605281fb00e202bc05d829a805715a439d890f0f91006600a8007039a09a42638909068a123448683a5013a181c015814b06ce0af446880c5050a016405480e5008e011400c84b10c5218e424c85bf11c6012403382f30efa03ea054c015000e24241a2802b121a0fc400a800704d2242430381cd091a0d141d2809d06ce234401580c5050a0484091800303e2035426388a30152242400a8007039a131c37e8345120a0e941348607091a02741b388d100560314142803900b102a615f839501ce0f241e5823b06fe0df426f86f1095208e2050c61f0de21b7a04fcb4b161e2bec174857d110a1cf41a6877507720f1a04dc0a501a603a448a4099920a1ce44828077800e09a404e8147093621ac0f581cf038201da047c1e90c6102364828569026a043c08a85290a821e8c09d408b800e0052043c62d018d01de118878680df1da443540678ed2225c13e405b85522c3c2be812a80ab23cc640840910f60082028c95b00a900864e2869f01b203d4010404b800e2424302856f056a1da2024c909056a181201ec1c9130100de5a588c705ae23f43ba8b0f15f615f44c580f0806b134439e8007169500ae48483a50219009e61286c080472c3c09640218782133c050400b935e0026024898d1349001e48286370042131c48584cf0d5223142b48739000e0fac30d8575011613f2003c06f000e00fc0228523121200842638907121600245c4800b07de209c4148023013e1edc01e400b8042093c263890b118a1aa40378007007e011429189071212133c1ed85ff0ee601444ca800b04da24242a7802b03e5002e347803c801329c401a8a850e7215a401084c71216040c46286a90a7e2c3c47e800b004e0024650806f000e012c608803f008a09b44838909099e132c02d83db074a338463c83d1006e0fbc612802316be1c54465810913761bb4317801b128a019c08f81450f8500de01084c71216231426784cb08ea1edc05f402387b601dc2a7876b0846023c2e281e1042e086420640098042131c03785230c9a203c48587b1118a040c2b487390152045c0a684d6800f0084263890b0996133c31b8007089e186c04c4007806a01bc29180c90d1a1a4c01180210996133c31b84c7121621bc25a80090efa1ec400388548047328401084cb098e242c31b84cf10de12d40438b89161e2bec174857d110a002c3ef86910afe3094632805b19c231e453884bf017226ec18989370cd60ecc01b88f30d161b0429f8945133e2d7c011811f0a122a12045c9710c4202b2014c6850d9d006e4ad841d19de10440148101003501be48280210996131c48584cf12120e9404587b700de02fa045c021098e242c48483a5099e23140378474810f21bc4bf845b0e16166c307846d0cbe1994293406f84d2027430d80da8053256c632841d19de1b04014405b9216108430087810ef61ab202ac66b12ea02f2014c4110186021c1d9829f00aa00da010c02900420d14484403d92b21452010c021121100962ee89050ad22202010c021120e00a415f87b101e50086483802907b21224012801d057e)) (q (ReplayFast.packedGroup 6 0x31e46508ce118ca040c07980a70c6202cc1f785670052009c01281bd0cae2174329814b184a00b457d82e9000e2d2c16b809f137605f442d805f10620372016c93700a100a600a8269000e24241d28009000607b40a586570cb609dc0e9802501b6182c017872704ba107c1df87b304e61b72013c00315f60ba45a582d70a9a0f4400a8909013a0e94650801d00123384632805901be134401a811d03be1dd45b989bb128a021a012c5ad0b75008e437828f002a18dc0e0810302a218c40ff8203040e0fbc2338871081a00bc26084bb00a60562002c909002a0274002802184d200f2002c909028a0d144378641008e007c1a3827d051e031c3b68015074a00740038269120a008400a8909013a000c003826900620b8c1a2886f0c82011c00f834704fa0a3c063876d09360e9400e814b03be051c258865708a6218402c80db0dfe1bec03a80ab005a0a1400282b9058620ac06a88b9019a008c1c384bb0129008e48882fd0c820cfc01485430f19008643581c1049e09342a880b7024e0a7448889290042220c485402181c6046401284e8803f005448483430091007600c8015108e2424267801d00062bec1748b4b05ae02f46508b8901d2039c63282e300660054423826900122424267801d013a00f40018afb05d22d2c16b849b017a0e946508b8919c2319401088b503822d7c09d8023120a2a1415487750e7a26ec677841d003e005405e84cf12122234483401f920e053c3b68999013200ac02e8c79063a04742e9801f128a009a019c92d0eea30940a789bb18f22414542805b0d8200246708c65000618dc43789090936005404e8cef083a007c6468c8f0fa61f6c29b83bd0cb2036439c8569029608140df861f0201008e00a82691212027401e817d018a2192010c015099e208a004c0230042005448480030032002404e863702ae03bc4348907006604ec01f84cf0642241401d8079011e044201fc88d120a1ce42b481170b02178c29180a48047008400c80151212027431b890700460bc409284cf04d200f44cc4023921221a400c80ef004217740ab8023064205540684033802a00640108909120e027431b82f1024a133c4cc82690079008e267829c8043006402b40098032002426780ef10d20c8408d816101a1002e2d681308013000c484801902ae03bc00a803f02360024179811302c2013c00585ad053a09842ee804a8017005408d816104d2027408982f30c6e055c434842f053a178c2ee804a801300fc5af80030c6e242400c815701de21a457d82e9002a319409a8321021204345c4801d017a039c677887d184a09a45a58ca10066026404e82d70bc231e40058c7901de21a419080bd15f60ba409a801d16960b5c6508c25120e18dc084887d19de039c5c4810d002a16b42d485af0a320ec4130883d0ce219a4332892d013e053c39e866b00121dc4259834b026e1f3c16e80c91209002654289450046010c004400b80b210bc268811d029e19ac00581150d0219fc0e7810f1209002e57d82e916960b5c268877513762d7c00a8035078e221c021868b11e61024010887b1902002c48285df16e62dd429a89830dee14a4348832705a5013e05e878502b5012e09d89050e7215a4088822903d2023414480f30ebd00262ef868b135e002402a403f800600644348015121200fc003809d00960d1c03689090006006400a809d02ae03bc434804f108e1c0427e896904d210bc035404f85e624240258003000e0054434887104d2018c2d685a909ce052c027406d826a241c13481c100da16b42d484e7029624ba036c01504d2242404e8063007a1db2035c1c10dfe042c08f4063802a09a42508909013a055c06d802f007a201a025c01901de21a405e87f1064100fe484801902ae03bc4348033017a1fc419040338e82241a001c019002a00cc001804a8067005413a8909013a000c01f81490936018c48480330efa242400a800301ae228430282bd11c5018e1d288a10c0a208407282b900fa03340038177011207ac06a80ab01320a1448280630246066c2228385122a1c74076857680671ff40354003921200cc001406b8ff602c2019c0150bc2001c0198847099e15bc03680bd068622fc2bb83bf039e09d404e8195027607240a4849b03d602840498906806715bc0e780bb00d5000e2f080151212001c2b7809d00da07241d283430112108c45f803f10de056405a84cf108e15dc4848077077e09a40038149013a126c0f580ab0ade07040e7861100060ae420c893b06c211141b780c106e6026c07589050816188c087400380f604ec1348285120a000c01981390ef21fac04182f3019502d600a8909000e02741d2856f0392108c01f8159051e0d0c3f3806d0bc2073c0e0813b04d2052424d81eb01fe030c2b380b5057a04b411888ca825b001c1fd801504d2052404e849b03d601ec2b781cf01ba00cc48287eb0bb20bcc2de88e2816b005413480070292027424d81eb074a00fc0ac807b0ade072425b80dd00661af43f54077877e01dc482408b802a09a404581c1000e02d4045801512120e9404e849b032a21ac0a584b105ed02d6320813307de02d409641338116241c47c8463016a1df409940b581160054484809d074a02d448282690072016205ac9070382121c05a8015013a126c0a840df8936016406f888901b9) (q (ReplayFast.packedGroup 5 0x2424483801500020e9400c8009000e02743be81c104d2126c01e8549000a126c4828001002a0a4c1d280190012001c04e877d038209a44078939000602a41a18140800b2414407859d12720bdc002894d120207ec0c2856b0846005a002c00b003900060018015120a132c39c80230ad200040068011006606ec00f82f9001e000400680110066241439c80230ad206ec17c80051211003e00783a51211003e48285690062008c01589110a05001600a8105120a132c39c83a512220232000c015120a15a413487390062001c011800500321ffc022880f0026028c27480d30c3e073c36c80830042009c000827d01221522002c015000a241c00984cb13322422002c907120a15a400a82ef000a241413484cb0e7200c4011801b0052003c016884913b2127c1c7814d01c20092019c015039e00140a0401787c209f417682ae80270054009801703920502018c909120e002400a888d0996000a010c0f9120a14ac01040198032022a017c019017900b600c80f08053006409f4027803202b2012c01900e1008e00c813a80430064083890a803f006409c401d803204ba00dc01902a5003e00c85c8801700642e64009803202e2002c0190979000e4838019002a001400e877d000621bc190826901c618dc081885710fa21fc23183ef121204f424d809d074a0b8c482859d0fb201cc2d087f70016070447c8008801704ec39c80af01e6158c07b86dd0cca09cc32c827703a2245a004c03905ed001600c8009000a000c00a886f003a18dc081801f1212126c04e83a5000e09a403782e30ed2019c0a5874901520a4c040865b001616e405f856d0cd219b42d14009802a001406b800312120e943a086050572304404e849b06ce328400e828f05e231e454280070012003c07a80e30c7a15ec33882e300ca01fa007c015000a035c437801d0c6e040c6508909013a126c1d2874106ce304430282b905e200340078c79150a24140038009072e1774147826902fa017c04281c1049e02dc5af8b8907de04a404c85690e72009c2c2812a8013000c57d82e905521e6c5a5854d0eea18ac00e800919c2005458780370afa262c3918c250036033c5c4826904a2093c02f8084800b007c00489090936005404e83a5003a000c1a28145068e09a401080670eda0a3c43782e3027602640028c1105760e9c020882b02b2033403e88b90c6e0c24081844701e618c405983ef0ace00940de87490a320adc4e084df024215140d840058c6e000c57d82e9000a001c5a582d70a9a2e241e88009003a242400a83a5013a126c00f8345028a0d1c134806700421db40118b5f013204ec171886f051e) (ReplayFast.packedGroup 2 0x48380031212005400282ef099603ec00280150002002416282ef09960e7c07e81c3038209a400383d7090e09f442c82f508aa050c0304009800a005400084cb04d20bbc1cf80fd04f211641eb8225012e105420b874700a6087413f82ad00d201342ad4005805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840009060000080a00000000000000000a0084000000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840009060000080a00000000000000000a0084000000820000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840009060000080a00000000000000000a0084000000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 86, 91, 101, 103, 173, 175, 183, 205, 206, 212, 215, 230, 235] 0x840009060000080a00000000000000000a0084000000820000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

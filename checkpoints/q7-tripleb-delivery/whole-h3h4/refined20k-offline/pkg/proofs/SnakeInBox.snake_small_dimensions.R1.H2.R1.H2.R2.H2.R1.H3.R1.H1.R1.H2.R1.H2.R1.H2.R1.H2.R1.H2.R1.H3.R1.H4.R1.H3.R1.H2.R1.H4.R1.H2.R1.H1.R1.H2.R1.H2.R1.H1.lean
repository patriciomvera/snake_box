import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18c7112ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e639c71863)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bf)) (leaf 0x2023045f8a1)) (.fork (leaf 0xfa1742d81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1ea2d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xd619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a224446889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f859) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x79072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6584f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0x20220438861) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45a89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b7)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc21742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15226444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d452895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae34c63857)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10216d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x16224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc558a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20238440861)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19e3346584b)) (.fork (leaf 0xda1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x18e31461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1822c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762d459833) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2cc52895) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x18620c21803)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d432835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5702e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xc21742a81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e478881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1a228448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x20220430841) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762d459893) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17a2d45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bb)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xe61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1622bc4782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043e861) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1da394668c5)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x10615d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc32835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde14427847) (leaf 0x85)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x10c163) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ca38c62865)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x63e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235469895)) (.fork (leaf 0xf21d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x16228448889) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(finish h)⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1e638c39863)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xda19422825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646a899)) (.fork (leaf 0x20220438841) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45689d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [49, 57, 113, 121] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b9)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6604c)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xd618c2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a899) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457831) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639471863)) (.fork (leaf 0x12e25449883) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d89b)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45689d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x108a0f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233c658c7)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc54831) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1b432825) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bd)) (leaf 0x2023045f8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc70881)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b875) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x16224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1942a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7506a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1b432825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043c841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da39452865)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1b435863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d454839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c718a3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6421d8c2ad0ef61afc35b43af964e040c12443ad964a1b5c39d427d838e09f21d5c3cd07920a121d4ca7114e606560ca8b2487472bac5618a6316010e7e5988abd15ae0e621cec79907290e6e4608bf311890e665988ab318022aba1cbc9dd13be09aa1cac8d111960a4a1c2cae116610e0e4ad895f05250e0636b89df0d6d0dfe592874517ba1cfa1becb8b0f2d0dee593824916e209121bcc349068a099a1bbd00320250b361668e3686d30b3471a4367859a38ca1b1c2cd1c610d861668e2e857b0af46a1435f857a35021aec2bd1a7d0d6e15e8d3c86b30af469d42c1858234d21a9c2c11a650d3e1608d30869b0b046974347858234b2162c2c51a250cfe1628d1086730b146874337858a343219ac2c51a150cce0058d0286630b84659432f85c232c2194c2e1195d0c361708cac86170b2c64642d185a231f2184c2d118f50b5e16b8c6e85c70b5c63642c798be0b8c1638c50860f0b8c62642fd963e0bf2182cacb0bfe1e5a181cae1109228a2180c63915ee1f62179c35504cd0bae36a874285d31a7434f8b3c85cf20c451d89fc85b720c451d8860859f393c4258e50859b38ac0008e2c8323064459242c9990a321c0444097812e2c9a162cd07055a3422160cd291a56043e36c8b25021e2c9a15fcd1516d2345a15ecd37056634e2091ccf519e62d8c666400b80163384678400b85ce048c1708cb505be329c16d8c9305a2320c16082bf058a0b2416682bd001640448078c128017002c61042bd857a30ba166c2cd18710b261648c46858b0b1462b42bf857e319a160c2cf18e9048e17082df05960b4416b8cc9199632e46598ca3194a325c6478c7d18de0ba416382c1189e31446258c3f024630f2174cc5f0cf6316a173c2e105be0b2c66e8cdf199a0b946628cb3194a32346428b57190d0b966668cb716c232e2171c2e318760a7461e42e3858230fa170cca9055e32aa16fc2cb05b63242165c2df05c20b2c16382c118c2318c62d8c4f18a2312c61f812118790b8616b8c7085bf0b4463f42db85b60b5c1678c7285b70b4464042d798d2000c63542d198ee0a8c63c42cf857e0b2c63242bf858a0afc62a42c585920b1462242c9859a0b2461b42cd859a0b3c807900d18210b3e0058c1e859b0af461642cb857e0b1c62942bf858a0afc62142c585920b1461a42c985920b2c806900b181d0b2e0058c1c85930af461542c7857e0b0462042bf858a0afc61942c5858a0b1c805900918190b1e0058c1a858b0af461442c1857e30c416082c5200e401460442c58016305a160c2bd18490afe15f82c12012401c60542c18016306215fcc27057b2c7c611400b96363052004c0091776002a15dc0091772002a15cc009176e002a15bc009176a002a15ac0091752002a003c009171e002a002c005169a001a159c0051696001a157c0051692001a001c005168e001a000c001168a000a156c0011686000a151c0011682000a14ec001167e000a149cb21163a2ce2142cb1f16362cda135cb1d16422cd2133cb1b163e2cca132c00b16320022131c00b162e0022130c00b162a002212fc00b1626002212ecb070015096e57f800a84af2bf4005425595ce002a11ecae5001508ee53d800a8473217c003423390ba001a117c859000d08b642a8006845721440034223909e001a108c84d000d083e40c80028417205400542099026002a103c81100150816407800a83f71bb400341f98dd2001a0fbc6e7000d07ce372800683d31b8c00341e78dc2001a0f2c6df000d078e36e800683c31b6c00341df8d62000a0ecc6ad0005075e355800283ab186c00341cd8c32001a0e2c617000d070e30880068383183c00341bf8c1a001a0d8c60b000d06ae3048006831b17a4001418b8bca000a0c4c5e3000506162eb800683071754003417f8ba6001a0b4c5d1000d059e2e6800682cb172c00341618b92001a0aec5c7000d052e2e28006827b165c00141278b2a000a092c5930005048e2c880028243163c001411f800e1634002411d800e162c002411b800e16240024119800e161c0024117800e16140024115800e160c0024113800616040004111800615fc0004105800615f400040eb800615ec00040e9800615e400040e7800615dc00040e5801215d400540e3801215cc00540e1801215c400540d58abe0022069c55d001103462aa8008819f13a400440cd886a0022063c43300110316186800481870c2400240af860e0012056c305000902ae181800481530c0400240a7859e0002052c2cd0001028e164800081430b1c000409f858a000204ec2c10011026e15e80088133049c002408d82460012045c11f0009021e08e800480eb046c002406f82320012036c117000901ae08a800480d3039c000406781ca0002031c0e300010186070800080bf02bc002405d815a001202dc0ab00090166054800480af029c0024055814a0012029c0a3000901260508004808f027c002403b813a001201bc06f000100ce0368000806301ac000402f80c60012016c05f000900ae02d80048053015c002402780620002012c02f0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x224c595461191222caa307c2ad01d910de15a84368c1b0acc377460b854601c201ac29d006904a615981288327064c59240658006019225ac4b5165d12be2578b2e896712cc59744b189622cba304c2ad0d6d090e1218b26848b0914593424184822c9a161c0070585091e1238b26896f12dc597460191122caa2fec88b165517de15d8b008be3223c59545eb955e2cc22f4cab31661179e5558b308bcb1f5459445e3956a2cc22f0cab11661177e5568b3084f309e4594427b84f62ca22eec2a30bd5176e3eb8b288ad31f345944339801215a216bc33905ae33f4679869719e90b5e67082d68baf2ca43e78be30fa5144659487e70a210c5e188831704cd17563f185ff0ccd11be2d5846e8ba72c94081819d0335174657b83fa8b9f35f43a88d7e8b9b1114133459b853a219c2df859a85d72c943a482ea8b9712d459745938b26317216bc2d719d1161e2c38fd68b93161c7ea42c9859232222c1c5831931171e39e8b248b8b223459545b1817a074c2bfc2a3069215fa2d7cef512c23bda2d4c5ad112116963af81bb05260014142459f9c220aac70745999bc636fc6e345979d46234c752459587f62d7c202457790061f32210c6390f990cfe1ca8577052506660cc8b2486672b0c55e8b3c865f0cec200430b964e092c12342e58812108420242e1965204ec143827a85bf137c09884b88557202459482ab164d0b2e09d84ec858b03fc14a816c85830a742cd42bf91ee23cc13542bd87960f1c59d400b857e0cfc15e82c105a2349c162832f0616002c16582df05c2340c68282e5066632e467a8643190d0cce6468ca5066632e467a866f192d0cce6598c9f1962331c66c8ce119d90c2e1858cc10666048c66a432f8666048c1978cd919de002c682433f8282354215fcd671aca0cfc15f8d54867f0b44691835306be0ca60a08d4e85a30cfc19482d719de0b441978cda8653340416b8ce119d10b5e1688cd719aa0b941638cbc85a30b1c1858cc2858f0ca42ca859705a20b5c2c982c68b2f0b2464545958b06326a2c9cc590b86316a2c8ce1d000e387a2c7ce5d000a397a2c6ce6b165621a4736458b9e5e271c798458996563ea45308fa68b0f3f4c2aa8fd08b0b3fcc15d8ff486633fec0048ffc865f0c2c66383310b060b7c651430b865e1614164830a8b0b160c64f41419a8a351c0a08b2e847f08fc5934583992a025c64b45819d3a3ac47598ea31d4a3a5c5cd8e8e808716b458d80428aff01f4038457d965621b44cb85a1111515ee17a831105a515e636a87408aef20bc449457391aa15ca2bac5f90f2d15ce46c8292845b08cc11689fa8ae323f42fa85ea8adf043c04b823e8adb234c595456b8bf60a8c47e860308bd0616592873f03c6061414945678ac21e6c2144565837a2cea0f1cb250a3a078c39f45618f3a1e841ca406f964e01bc2afc09305090d465988aab17fa2aca179c35105e509261248b268abb18e440186808ab70ee405583be8aaf2c940f081e90e7915565648b308aa71a140d885518d220a4a2a7c1c90396099a2a6cac5139e2ad22a2cb590439150e09880f7033a05ca2a0c24d01ee087a29fc52704a2086a29ec10b047d14ee0e580708a6f02cc05b82668a6b12f42618b3a83631a140d8868084eb09d413f8b8d0fb101be11f824500de14ce12782848a631a943538b3c8a5728f451c8a3714760a4c35086a3167914867c38a3f1f11147e4b889770525147639d8b248a372cbc25a8b99095d14664d689b91679145e4ed84e28a2b1db43b48b3c8a2701b41424403921e100a288cb290df21dfc3e7450f90d609aa286cfd90a963f6a284cb290fce142227cc4d509f1142e3f387ce8a132ca43798621100610ea270cb25075213840cbcb6d032d141e41f84670a0b29045228b3c88f326f423c45039b063662280cdd304a6375227fc69309fb1a5423b44fb9376263227cc2fb065913de5e2868a89eb2ca437987d689e729d425644f1909229c420d44ef89ae138a276c275165113ae592819b16de0652274ca2d17e628c2273c6f909cb1b0435b4479901611e2256cb2f095a2eac25844e3895a2cba26ccae1072e28b2268cfbb056e3ef213ec7e70ffa09f459484c9970e09d2263cef5079e3bda262cf871f1229245258292897f2abc5f48ab489770ffc5cf83fa89573b1c76e44a99e7a0ad479f44a19fba1282253cb290c5e2bdc3e9444988923f9a250c4491fc9126651c8a371679125e311866489231bc436b83b088f7291c59e447995e22c2223bcadd15ae2cf2236c46d0d0d11ce486844084ef2ca413b8b8304e511be3f386210cc911b65e1868888d72c942458485032d11a65798add100e2c22233ca2b180e28ba22fc61d0bd511764d5899707f9116e2f6826a88b31dcc35b4457871e2e441c84455964a137c0ca445394f212b2226cb2b11162fdc444444b92ce2cf2224cfe105723f8a223c5c1086511063c0877f04d510ae484842a88771f445f487d6886b1a045e886828867200c310868088631f9c3108662885f2e8c1fe442b920e09aa0cdc19b164910a646688cf167910763318bd10cc109f659487fd04f9106e45f8bf7117910663f383d6882720d456289f8882309dc594427384e62ca2201c90d04d50f8615c855687bb111c1818b3087af265c317866287ab0a4c1ca883d11890ede592810d09ae) (ReplayFast.packedGroup 6 0x91a3cac7010dfe09aa3c9c73f164a1e4638184ae8f1f04dc133478d812e1a023c3c7ff100e12623c2c1b10d0a060c3a54783854e09fa0c2c8bd1182088c0c247798df61be413545a38b460b023b8c2670a9e1db23b7c0f102130424307407986aa02d403c476d81e204ac307476b964e093c0498242837f06fc0e286868ecf2b5441a89fa89cb1be427247638bf61a3c333476185260e5441f88c68ebb28044ff88310d960a4a3acc9ff045e27e23a9c9d113a609aa3a8c82b0c790cfe19f8b2a8a7702ec29d41ad8a96179a0d3c1a7035a0eaa3a7c2890176071c13f474b947628f414947459056193a3a1c2ab054e1862123cb27048e2d6c1244197964a065c0ca47418aaa177a39fc4af16f612da2e6c4430b991cf615282b1167504be01e80b9025e00d239dc0f902e51cd616c82d28e5f0aac15385688e5b1ffc3ed86188e4b06740d083aa853f0a3414f86188e47041c307472182d62dcc0b6471f833a0684142471d810a0e2a29dc2a7051a04b413f4079812a01e429d471b86320c6c133471993ae2764135471793ae210c31e47159e06131a389cb290de61f842f243a396521c0432085688577265415d87f707450d8e7a88f2506c51b1677d8f0e8d630d3477546af9da23baa356ced11dc91aae7548ebe8d5339fc74945919cfe3a622c6c5910b191a7e6ec8dee8d3b37646fa467b868e370a33ccdad1b8519be6d68dc8866b0cd46cc40b3816635d232fcd591ae916960598d6e8b3f35646b7458f8b121ac4788458986c21abc77e4361869a1ab4773434d869a1aac769434d86121aa47604309859e167c75542cf859e163c74a42cf859e0c241a683611c810b3e1678e808613161c184869f1c0d161e2c2869d1be116161ac867b1bb50d661a386791b890d1e1a3866f1b5d0d1e19a865f1b350cd60a083591b09050605983471ae102ce19a81411ab501c615180b300f6077403845598eae06cc2d244598dfe274c15686d70d86116222fc9090be60a8c3be860708bd139e15689d90efe139a022c55900890b1e16386c485c70b1c67282e30b1233ea19ac2c7066a161467344d189a2161a35bc4d10d6d1ace35986b68e233e147ca470f9f063e52384cf851f251c167c18f928dfb3d747b946f79eba3dc237acf1b06d11bc67798f088ddf3bc478446ed9de63c1a375cef11e0d1ba67638ede8dcf3b2476e46e59d3e3ad2371cea11d691b867508eb68dbf0d7474542cd9bf60b3236ecdfd05991b6e6e78de48db337446f346cf9b4a36e2005c00b1b211b1e0058d8e8d8b339419a42c78d8a0b1c65f46c59976334a198cfeb06610d7e7f4833086a73fac7f743299fd23fba168c2d11af10c1e1688d7680170b440058d7a85af0c1c6ae42d18d8a0ca41af835305ae0b4469246c5860e358a35dc3071abd0cc67f6833088933f7c22445879f9e161a35bcfcd0b0d17267e585c88d6b3f242e444d19f4a1342359cfa309a1164e7d085928b173e7c2c945839f36160a1b4cf2d06d10d9e795836689533ca4254858b1e6d12a62548f448d633be4357cee30d5b3b3c355cebd0d533a9c2cfce910b1f0b3c73e435d9c960d721adce4706b50d3e721834e8b1b38fc1a642cf86c216342c78e3d059e394a2c7c58f1cc116362c68e6e859b383416643379c160cda186ce0906191646702830886c31a7c1b085911c06167c70945918b22388234fcded0d3b375c33dcdc10cf336ac337cd970cbf36041accd6d068f05046ab433599f20b8a0a0c58902820d641a38d1919ee0cd20a0c1411a91162667185859976333a164cc4b05910dde62482c886630ddc19885851ff10cc6198900086ef0ddc2c485851fed16261988ffe89a313447dc85891f5d13462688fc28b27164c7db85891f59164e2688fc08b07160c7da85891f55160e2688fbe86d30da42c58f3a86d312a47a4436786ce162c79c436789523d1a1b1c3630b163cd21b1c4a91e850d761ae8363059e396a1b1c58f1cd10d762c68e7686b70d6c1ae82cf1cb10d762c78e6686b7163473a434f869e0d6c1678e5686b7163c732434f8b1a39ca1a6c34d069e0b3c72a434f8b1e398a1a6c58d1ce10b36166834d0b3e386a1a6c5911c510cde1b483370b3e386219bc5911c4d0c361b3830d0b3e385a186c5911c490c261b183090b3e3852184c5911c450c1e183835d05ae347c1a7430782823532171c2e306b60d3419b8d1a85c705046a542c9861a160c164830905c60c1c2c9465d9f6229cc7d9465b93b21b0c3bd860884172c94400868504161cf2270ca7109c103b61568145020e03b2328c28701fa0872327c00110de21144114579964a1d242bc44219652200c210464d938e25e4200457b800215ea21fc2ad087e03cc0764571854615c230ec2a30c3a15c22a2c24d01ee15142a044e5855a13922a6c2a3012a01c229dc2a30a7514c62a68b308a5728dc51c85310a550ad615a896b139911e61568143021203b2004c00908f10f7621c83dc88d3002423442db800a0b6a1c0c2ad0701192e67a869719e5010e0218b2a8c9319945e5866a8c8f05bc5b281708923277c248443b88762ca2058c2af0161191639f8b24800f001c40b46438e822c9231ec00110450ade15b8a7e85730ae4574461b800a21822b1c2bb0ac518663e98b288c2f1f3c59442d380020b4a2ecc0030bb1185615a89cc8c27))) (q (ReplayFast.packedGroup 6 0x6423f2c7e514b617da4dcc097135518fe320863f04d5269616e89a48213051408449ad965219044cc49ab877e2e4c1de4837906e2caa4d3c1731272144a4d2c39316aa0e32285cb290ef2142a4ccc0eb01ce266459449a194662f74516499b8fc617fc33149998fc21de430b498593f62f64500498180060f641424847908e18f24bfc9d712f125ee0788295042d25e6435875092ef06d40dc82bc92eb29c418148b184d61c64458406180c203b459344198b5610624b9c9cf15c22ada4b8ce8f1d5a3abc2cb8e7b0d5125be44b833b080906ee19d80bb084a23520d9cd7d1afe06cc0dd82848aa31a3c2a8408782da021c0b7496d8b821a12062c0c5050925ae312866692d304e40b6496799c2048a1bcc379104d258631a86fb0b7a168a1c4c9610711248e04289230a5e25865ce838a85670acc149495d8e321d424adc99f13522cf2475ca6b119e216a40ecb290c5e2bdc2eb465d8cba3e043888917103923a631085da9047197447488eb1d663b14756882285af0ddc6b58b251aaa21fc16b8d731b0d256632e881c8deb23a437a436391d623a41b145838cba160a254c8e909511aee1bb86ba8b1b21542c6434f90aa0d3a2c2c377059216146fa435b90aa0d6a36fc8550dbd0c1e1bb830692a30ddc16b40b385920ddc05942d186ee0b421a6c2c910aa0ddc1a68ee4859f0ddc42a82c9059d19ee1bb82c90cf50d661bb82c906b10d86164885506ee0d82184c2c906ee21541848ebe8b4b0b241bb85a48b0f0ddc1648586866b0ddc164833482830ddc164814082470ddc1648122868f0ddc16483471b911b3e00586ce8d630ddc42a82c90d611ace32e86b289a3197426846b78cba1ada2c9c65d0b25162e32e858a8dfb23ac37e46f791d61bda1b3c8e906cd0da64748f1d06d1252e4758f54928323ac7ac46278c4e18ac135493f935217da49ec10b0c1d24ee13382f305f20ee249cc16d005a05ca0a3c143028e099a2bbc577165124de09d8b2e926b05440a98266925b14046f047a3823216d42a9479f8f461e7c149492b85261d2c41f8a2e925329cc271485f908a217a493c8fb11fa09aa445cac51115064e0c98b7b0335249619d83ab08ad0f6e2e08a7111790f4e1e983db1675248e042852f07110cbe207832e923f33d434b8cf2923b32dc3128cb885c73b3426382e289d31d2c4e784e89237273c3a589fe92332ca40a482a704f5245e2908f8e91b73e1c46d8f88922312bc5d784b0921721c4482c9b5131923e659282a711ef04340cc48618a5e2182479ce971cf23a0a478c4490d6a128447348ed89d2212424c8a6d145110be431886704d50ffe21783fe8d8f109419d83b880170ddc363800b1ad221fa005c307001523ae7a589d51e990dde68a80ff1a2d0b2659582c90b5a0dda42ac855165523a679088971e3d239e7f8833091cb04ec26a84b891c7173c6aa48e1807a130446ec0fd02d922ae05d8826831b04e4455404d831a062c3404039809a00e401a48db94aa294c14948d9882a105c59d473b833a1cea41dc41f080d2096412883b0c792356207840691671b2c458c82b13f122be17d8425078518de319863704d522ae01e803491531a442d3880f114f2f2433248a58d261a5459e48a3811217fc22b489f852616dc2a9404b8072012c01a4853884a271c1ca88530ec1227626b84b891331fd42d5841c85ef0bdc169489793562caa44acb250e921b542e341e583ca171a28ac9c505d226cc28a85d880e70244039469b8d361a6459e4893965e04ec26084ae91230c4c447c4250b29208e7618edb1dda208a446cb2b072a0a4c41886129117273c2f5485190a2184a417cb29054e20ba444c74905252186042886085c73b54163cee91dfd048e163812305c5221e06d82c291073a0c74b488181020f3422b487f9afa06946bf43df9dea0f7c77b47cd850a1c7c01f87cc90fb35f43af8d7e90c303f410b451f9dea147c77b485f905218f2187c315061e099a42ec1db03ba099a0e9c1d103a6099a42dc8c117e2230a42cc1e503f6119a42bcd7d0eae35fa42ace39106e38ea35cc6b90c11214e4e385b70735208e37887150dea3c5c37b8367104521465e0861084af271c2e088c08413082412b8b3c909f1824135484d9dda3c0a039c0730c1520e67818f168fe72cbc18987f2905f0524139482d80a204ba413c40f07f9208e3828f59103a20867b6881f9efe3e3a40ec6b30b16112435a832909420d7a40dcdb11b8d1cfe39f8b2e90332cbc26b87f6902f170427848158be61772409c0bb081e10022cec9f903ee280213ccb2904e62dd413c42c18b3a0b02408c68b179e1a12407c5a70d2219a2406cb2f0982146a405c68f0c0a1a1a16fc4c105bd1fce3f98b2e90132cac2d58a5f0bf9201630385dc8ffb268c2d585ff0fea198a3fbcb2f0292138a3f9c1490fa3137c27141838fce1f420b4c18302d219923f5c8dd11b62cf23f4c68f0bf2199a3aec74b0eb91f7605a80b904cd1f6e53984b08faf29cc26f88bc8487090c5b682448fab09ac3ca82c08fa71cf40cc47d18de61f623e7ca7309611f360b78b6702e91f1e16e83c9072513be09884ee8f8329cc26a88bc8f6f1e043bc85a308811ed64ea87928f671c0c09d85688f5f15a45f086188f57168416047a580f2153c1338063042d1e7614c82870c311e66593824d0206) (q (ReplayFast.packedGroup 6 0x1f663ca88030fb119ae3338bbf0cd52da659885e90bee11da5b3c0f30e452d8e6c981cf1b2924b65938dbf1b9624b20e7c1cf164d2c8659589a316412d862a3833896bb26fc7bf486f90de21c4135478f9476280209fc13f0f1d2d662a28b4c96af264c49740998d3e1632038c095068201c203ac0750132091a5aac5cd126a12ba5a9c6ad0d892d3629982850106087a5a5ca3b13092d2641f88c2968f0f045ad83c28447088c11989a0847336a42808db113dd08ae115823913412d1656084b0968703d40764b41932e225c2024141923a338448f8140967f14cc1244967923a259a117cdb31b8e2b22108c211045e268259cc9bb11912cde4a58e9a966b047408c883f0e962682599c267012a0ee2596c36d07851dd63b9877504d52c8e59585a110da265c3084b218b42184258fc1490f0521de43a88770cc52c765178bf514612c6e07f80fd13f125a601e8968963301043084b178b7e2c5631687aa96272ca43f185d696232ca43bb85d6961f0c346ee8df290ab0cf41334589811a0a121ddc3b9173a0eea254c2e3048510fe0e3827a86ef1d5c2e3410b821610fa164c94109520ddc42a82c90b123c52186c94106190d764a0835c8b1b25042c6433792820cda36ec9410db90b364a082cc859f2504167430992820c22586cab911492c2e311899713192c262aa85e2960f0cf4036c2ed05a501ae036806b02e52c167ba858f1efe1c444ac85211f1d2c0e59482a704e52c064dd818495ff2ca437f842083f72a543ac81fb05252bf65978439006f13042594031806200dc1dc4afb8b8616ec0c840538786014c1dc4af9850e1e0a57ac9a30b56198a574cb31159623bc2f54ae78626208626f84ac8dcf3a0c74e85810dc23b143738ed90dd63bb437a8f030e0a292c410895895cb03f414381d300fa085a571cb3115ee24042f34adf8c421f8c3ec4adb8a5e085a56cc555158e085a567c5bb15552926592887114912b3659285c11006078a46fcea311be3a92564c5011bb92b065308b2a945728a46018a2a957b181c3404abb85322ade155827a956b09441258b3a8ef71dec3be826a95670d5c2f34ab1964a0a9c0a483b6856b1a8c15a49419c020a646ff42d192820b445578d7285a30b446c54aaf9afa35fc6b58b7f1ad12ab675d83571d712aae31587aa95531c6442749f78d9a20d44fb8c0313f12a9e2aa8ac5071d2a9653984e2954715542f44aa18392114449e4a9f810a0a5410b8a9b9702085254cc041052a05d254bc2ab04fe071c59340ab815202ac1c842ef85de0b4a160c86d05812a564fd8bed13fd2a3e5928131032118d6318863504d5068e0d1819f167526264c4886907f901561428533010600ee02a8059007602c2414cd550cbe361c6c4887f099335a42cf428d965202ec146841196521324208463d96520a1c0e984ec857f20a415f863c8f07071c3c149639dfe3c042d78ee10d59112e4b1844a951b2ca414480bb09d92a2e227845114812a1e10e81af96b2087a0d4c1a9035e0eaa1c9c39116b20e4a542c52d0ac52a0656782b88db31b646df8dca94ff2b1c4fc47d3932223d44c647878cca070c33147858022005c17982f5084a0ee237ec7870f091bde59283cb078e1c943e945158b6e145213ac2750c2d0da61b486fc869f0da437b430d861a0d3a183c3071b1525061688d8c8dfb250437e458f92823dba1b1c4a91df63c521aec36310aa0b241bb858e86b70d6c42a835d1d1929161ad8e8892970d6c74344a98952252a1b3cf1906cd290605e8a4492bb045c5204111822225724ebc31704ce17344eb471d851202ec0a4878280cf14bc38e406180ce0182474cb29100623a23d1c1170f45217e431885e9117222c5984257884a095a53ec6210ffe1a4c34244ef89de2cba3c9c793165d278e3bb8b308e5b1cb45944717920e1c5a3b7c12b0edd1d165988ac5139e2ab22d4c9d10e8910f621e82f90e690c462d48b2a85ef0c4417b497f921a25fa2bdc443067a0b642bd419393c62ca2084c451021106360c98b24816f02dc0c64a7b83ba02f41aa854c8f5f1ebc594465f8d76197a53cc33b115d29de57085e294eb113c228826694d71ddc2ef4281899a136c1404a658b4e1842531cac51661295641a8ad5125d294e59888ef15c2222a17bc44f05ed292e78b83668517170428e428185160a0459d4a498b7e0612522c0bf04cd29063a586cb13f5289e51d8841145909e61558278943302f430546f58dea1bda50ace7b1d0528460a083350a0621fc6b4403b8076012410d4a0d9dfe090e4a58f130951016e1218b2680b3016402f821a80ab015402d821a9113199c5de86688e9b1d3444448e79ec23da47c087110d66112447384a10d6a245e48b858a90733bb441c83669407165c59549f59d462e6c75246c58d8a0d8a287c86d0a1d27ce4dd88c18b82230209cc9bb0d0104d609a813904cd21a64348b2a8187030c1424057842e015c10e49ef9b8e37724f5c0bd0e3520864a0882082ef00fc0d081768a6709342994643964a1b5453885c717c6190a4f3c6c913f1240e47f890304d5278e13d8b5d04e527864e7874b1461276e0e3853e93af0bd419e8734939b1fd43cf49cb95c214c23cfc9970b56199229ecb270a9214f20dccdd30f3e37520dac1b503722cea4e4cf031f1e3c5c7bf8367137f25047b649bd89be) (ReplayFast.packedGroup 6 0x314e5208af898a30d9c40f4c4f964e14046aa895105a236a46da8dbf1b9637846b9833704722e342cf8ce1024507e60fc8292989b268c2d0899a98971f8c4744c498246167a623ce9b188b3ac45c74c439cf22b92620cc3d1dd930fe4798c0c981f36a46d8866f182d2e2e7778f02836f35f40db8d7e95cb16442cb8c0c955b303c6be496f802a003457242bf90d6044c15f46dd932e25ba30fc8670c3e2ab21adc6dd06b50b36166835a8dbf1b7436f4449859a1b7a1a9c44906a50ca622483288dd32e2c3744c3d97163b6a5c7cb8b1db10c1e1838b8e85a30b445c743379bf20cda5c6cd89171930ee2a58b2696ab2d545974ab395662cc258bc86d162d2b3e3808ace98732cac560883508992b9e5738b2e92bb046c4ae411181d6044258ac4390262130444e471d838e1c724cec86d16290ad64ce82b4960f0b5458349618b860aac342443d90ce2582030c06900c10cf619e843c906720cc593422f845e2c9a34fc0ff1279163634f858c97df3b547778f030d5e2fba58ec1b1072916d62da868483af30e4149874b05ce075c58e4c39947a1b4c58e4c378a56185424c4c358a561d2c2fd866a95f304b457c4c33810602c2618c7ed0fbe12625e4c6f51e062f225d0cddd0d3920ce6df822e87070e0c3a588330525161608c8ba0861b1614186443f96520a1c21f4b9f8aa22e7c2a94c2f8dd63bb437a8f03185b292c40fcf751ec2148440f4c2b8a0619ba34fc67b0a021a7a614c5bb0a392fc65258bf090672104419861a858f0b1c1b34b4f82e62d3c0b842d785ae2e32414c82917192e467578b90984f2c946b5887f059d030e06183c2984b0e544f94b67836a0a12095c12b16cd237e46f858c89db04d42764c23999a3554670891f1239308651d883f14652b2608f8119023a24aa388cac9164d1ade7bf87110a421ada60fc58f1efd0a0e141827e91bf2f8c34f48d79d463a9446f88d6983b21141ed416782ce198a600c84b077527d66aa8b251ad621fc6004971972227d44b84c1b9d2e30321e8cb4700a60f4260cc63b017615a260bcb270a023772411ce8f0b2e208a185cb27054a0c2a60acdf7066d030e029802f0185304e6c38b8c96670bcc5994c11956a086a607c5591afd30367568b90981728e451b88030b821a140d88c0985d21d2a601c5b7117d30062cf850297fb07344974bfb8b4e1d2a5fccb8104812fbe5258eff17dd272675886eb17161bd476c87051dda27225b2c21916ca086a2adc5031b650bf61dd80a50ab60ee442582fc97eb03c40ba434799c2247c1a34bf186d22fbe121895897d7200c1454be5838e19425f1c5030cf1172619d855f8756157a250c5c909412f8604a85b0818b3a1474b407580ea03125efc4ff0d152f7633c809897b33ab45c88ed497af089c11483b897ab35f46bf81b3055e2e9a411ce97104527264e48940979f3ba4506455f87860efc178855e979b37cc18640c58786014c0624bcb999a338448f867a9793292c38289bf1efe1ade7c7858b0d6d2f1e0e3852504a21942169c2f505a51b9e3f186e69783290413f45878b0e163240fc705137e207c4a04bbd8b4e17122d9cf87147e3e222b0ced71dd2131c77f439d8ac20e72160c5b305811e6631a81b08d571aa4355406f8f3201ba5ddc0f50c1d1fae75187eb1d492ee61538b26976335a45d88b2482cf059c3334bb18b4a2ec25dbcab5043d2ed64e289b3093126060658980976702fc0e943df9652071c48c43d987be0a1477a83d91ded2ec628188e312392ebe2e1819a930303240b6451f9dea3bdc1ef89810a3d2eb608b811b0d96246a3abc8330f1d190e59287570c852ea62a58530974f1d5c3af8292974b03c45504ba390060c225d0c5510f4616d45cfcbcf0d151916078860e83f305740bf864483cb07e40f24b9b8cd62caa5cbc8890cd22e562d6816c970f2e1c1494b9396520a0c150827a96c718b42d08662960b230c5e288c6955b16f43d548d791ae0a4a508c6c5098d1ad635a84a08cef154433b81e28dcf17fc3fe8b8902d91436556850d0dcd25662868b04923b2d8c48e8a1085932ab45b1891d05910d76556891d16c60d72473c50d11cd1976286865c90472ab42868822928314344ac46ab955a1aaa2c2c91d16c61612374caad0dd112ae55684aa81672474059434d955a24745b18941069919ee48e8b630cf50d6648e8b6306b10d865568b63123a25041b045a5923a16922c3c91d16c6161a19ac91d16c60cd2091c91d0245140e5b18502868f2d8c48e83468d9f2d8c367400b96c6002c6d28dba8d632ab45b1891d12821ac2224c50d0891128628684a097232ab47614b8f96c636825c6cb631b392e2e5568ec485230a440cf81729713268c2d68662970f20fc3b08bc5118513de27b86868acf2124519439d8ace0e742144b858cc60f5c31d83fa970718842a8866c91e31b5451e8b1c913f03cc30741018202183a184c6211382202c44f42cf96c62ab448e82cf0d562dac18446b78a1a1adc4784b7f90ba14ea5bdc5011b790f461e8828496f31b0c53f41858b8206c40c24b7596c624742d2850310fd1a7634e830c94d72cc45638a6a95b703d456d4343868623d41c84ab38bc230145594b71937625b223ac42d067111c6238847507152dbe07e8ada96d727d4747450d8a1a2c9a0d4cdcd0b31069e0d381a90579)))) (q (q (ReplayFast.packedGroup 6 0x304c6db896713ea36cc6e68599106a3d840988f0b00161b6426b8f7514a62fc43a58dbf13f608bc07f833706b61b941a385ad02da2fec5e682871bd10d1e41a8c67134613fc332433f97e212c2188c8850cc90c36593854f0a6632fa0fbc9f9140207dc19f4169934620d45928b2f0262137c18984e3096227545308a01186a05a42d3860083e735545928d6b10fe2cbc5628181199a259c4fa81fd1f8a25446b98c131b66268c57b8f0b1f322bcc5768a9d152633841a38c991782268c48f88ef1dc235544a882d1164a21fc6b58d73182636dc4b389f51b6637342cc88351ec204c400586d910d20c4c7478e790b2e1b7c372830d134620d42d08b210cc6199446783951226229452881f305710c364938c17066e252c74d8eb10dd20c344d188cf072a1af454a841314a222144af430d8c260c445308bfd01fe1b0c0b6830d050e3a0c6f4835919212ff64d18c99186a2a525e0cb25165e04c45fe8a7309ae30845e04bfd97e212c25fdce8f148a326a4afc8a50cc907ce0f989fa8d432cbc22784ee83fb268c41a8af315da04542fd862103fa199c54e8a93038a1a840e686a318ce257c6594bf1934620d45308c3917f62802532c8d114c92f0641a8c3509d20a4c0f089fa830306047e241fd8bf62ff43334181964a2bdc66e8181165e130439f8131164e334c5f48c7f15ce3c2c7cc8a53088a2c944b389f510fe35ac6aa8c530a0237a42cb8e8f12a20b446b98c131b6e36cc6e6859900161b6473c86df0dca30544a58e9b1d621ba46df822f179a3a0c5f88bcb013106063108b25165e04c457b8ae70b2e3a3c6aa895105a221fc6b58d73182636dc66e8ccd12ce27d46d98dcd0b32002c36c8e790dbe1b945f480fd030237a460a894b1d363ac437484c119a63c2c7cc8bc1171205b463481fd1ba6294c6708347123e305c1868dbf1d062f2c6464c699cf23e646078bcd1d06294c1ac8bf0978339e47cc85ff181e2f347418a5306b22fc20c0cb2f063604c42608c7f0f960a1c64581d30dce05b45c48089042e118c2e5818118d22f0266ecb2f164a04c447084c118fe33645934cdb8232169c5c14cd980f232e2186cccd164a21fc6b58d55179a0c346f482870dcd335e4e0860512ad208e770882299ab18c43d74cb98b9a32e2669cb2f0872135c25a46ab9cf21aaa668c8450ea1182e03e860a80af0a6402b80fc999f1f74207833b07f932965988ae115c5238614a88e097bb0684027819696f713045974503866632ca1accda9164e36fc2808bdc861b259c35d8d731826167c2818c0f1b520d641868b7b0d39239626088e490e71de46524661934616ac33042b790e60ada665c149096133262878b0a998f10f413541839006060a304c9df0c11142e0e781c70a15331625586ea99872cac4d18a5f106a16ac2264cc182060a1265fc08f00b532f63ee83fc93ef14246b54233965620d4119464995aa297c4fb44758a8e11d2119cb2b046616ac3244cbb96621ddc5658c0696871a140d88c08807714cc01d82848d0707245a140b18d122f4c341407f80fe02c265cc2670a9e2d0a65bc9a30b5611325e4cca904ce01441db49e785560a9c65a49cb9d06160474e8b8f0dc23bb437486f11791261659888ef139508ce59585ab13462b1452f898513ce18041198550996b1f9c310843a806f04c401b4cb385722cf2654c14d195121464288b2a996321fc6094caf9f32162a656c2e705252026595850f101100ee03f803a995702bc2994c09946e28e4604477595aa315230bc7e10eea185a4f7cdb113de2f3235cc6d30d7132a60a28266994f10942034ca58eee1f842f24ca391ea0d5c447485f93ba217a603c5e1180e177a2f2c61717a61792650c7e30c5e185a64fcddd066d32763ca85be988f252c6234c9b9d36325a64cc5a70d22199264bcee1188131363158c4c992b1a5c06b440b8816107c200435386a62562649c5a70cc9284675886e8869b0d345084c91965639e457286ab187a158477682430de21c547b486f5149626fc32e4c8f8b2e39ea646c09917e131065958e790b2e3a0c75886e910452fc67708b2b1cf22fc45728c410ddd322e2608c8499133d845958e7915ca1aac61e85611dda1bc438a8c5097e32cac73c8ae50d5630f42b08eed0e2a2fc2642c2871909321e42b887d18dd1aae74785970d55321607e817299072cac4d185a1089916162c2829299030a5446e46278c4e2c4a63fc319088612ba09cc5c1027131f626080fd0a5e12021a9c56104850cc61a9833098f7170c3eb4c7995ee13ea41dc40b107531de40188650c7226ec4f985c1163931d6497874a98d331a43b64c7390c6219c62a48179382205a638c84913820f6a62dc5c103612af640186ff0f2a18d455e4aab98b6106a2dfc5bf155531be1ca8b8698db045c2c244fb8c7213ea635c3950ec216dc1cd43679dfe0d9a634c0f102f605ca633ca57146e2802632cb29054e10fa631c56106cd30a6592880318513186594813b0519317e5228e9a98bb00fc3234c5b90861e52427c795109d25e63a9897904d531461a78c5098b3140434e8c230cf1257e6188c3483d31d2c14981e9152924be2fd895f125d2e9609b8ba4985b1bd46164c2f89562e3c6174c5795822c6a62ac26b0ea61b0c4fc45678d7a18221afcae10acd0ca6194835e903b2ca43bb87e31039) (q (ReplayFast.packedGroup 6 0xfe44348b2f06320c6c5958c9d10ba2cc40aa85c1137605a432d82ad0afe1c6a32dcaf7159e33ca31ec3ab168d09ce58b826b0da2196a0aacc9d165e0c4c18d831907f221a442e882f14e217044dd83db108a09cc1558b0102aa18f2580c9bb16020eb431b81b084e721741398935012a16c264ecc9d1661334604a857e993b273c5958869193a24346684c9d96522bdc67a890f193a108267acb2910d22bdc595899709f532765958869193a110240ac77b102a17cc339866a99e7100c5854cf190ca2caa628ceed181a31425bbcb2f09c62ddc25b4cef8d7a2a52621c9cf158e1d725b0cc43165529765b082bc8ff7297455f87fa99db301c5984ceb939e29da628cf6118a122263478888961b2afc5864ce981461f72673c86516553146770871505c631422c4c19900561622672cc071661337e4348b828ff71fec2fb4a858d1e06ac344484f8aa2337a10ec0ff0d8608721d3c6d10d7a213a16fc5cd05bd0e962618a8484830e941d3824099c7103420481a2825309340ce8128953703f42978a9b16dd337e4a189470d1133762a882930c0a1a22660c777158e17a244ec1491516227265fc04f0329239621c831311c901ee207807b071532ce0418218977f22a414942ef85aa0bba2f8cbbf0be1326e592814909be0a9c648c1970332013c660402b833200ac0c8416b852a03f46408b7302d532363f186650cce169c2fc874a98d3020c62ec3cd071d2cfe0e787770a822c9a4d6cb3f164d185e5948af70eee26b430b4c358e322cc2612c777158e17aa0f9cac503e5305e3668ac713fd2ff67c78f7f137e292c5f8c4c71e052f7e09884b0978315542f44545838e0a1c2a24b83958212ba108c2110c35050e0e3814301ea1c8a589cb290c422c4a414cc130b9e20a2596c13b0e062ca2590c8651849211e4158846953b265c4544a91909621241de46098df2182253fc77f0701144e2ae8bcc80fb0a643f3807d027e24e2017c02f0a250ae612982b893f3317414249e58d9a29fa327c39704d6100c3274599826216624afca9514022984489492f833a24ba2bec57d14fe1b0c201492f82060662411cb2510460eaa489c0ff0d9a05ca3d9c1310f662c9239dcac70e75208e08186f68e7724044b944b394c212ca210cb290f2a1082353cb250262137c5ee403789be00da352cd55059d017643287d2808f017402383be8c031aec5928d6b1ae632c21b2c36516591666260873a8053068401486468abb259c35d8d73182620ca209c451089e1f720fecb2f0262130463f41f396622bdc47a85de830316ac52f872682d3025c2ae40ed934624ba030c9cf00c2259c4fa406182d22cbc57b80ed0626165c73c8e8f00c206047b08ac5164a3c2c7cc8be915e62bb46aa895105a2002c43f8d6b1ae6304c6db86d91b6637342cc86df0dca07f4607833712963a6c75886e903e62c9a0fec86903fa17fc4d188350b422c84465839d0f2e1b2c5c141fd924e0ab438d8079164d07ce73c831906360c4c5bf81f71bd23dd45e68e8303e507de03c8ba50e3505a657b8be9158a060403080ed0bd63f1459783130b2e39e4747831906363d847858f991aaa2544168800b164a21fc6b58d73182636dc36c8ce1024627d46d98dcd0b321b7c372816919c2048c4fa85eb106a3d8459381f7165e0c4c74785971cf235544a882d100162c9443f8d6b1ae6304c6db86d91b6637342cc86df0dca0c6418d8b7f1bd230544a58e9b1d621ba407f833b187604c453089e5169e3e243928dbf045e2f3474181fd1eea135c52985cb08a2122438d8095077907f659783131f8a3e64529882283ef07dc5004169952a05a42908a53164e36fc5bf822f1bd207f20fbc169165e0c4c74785971cf235544a882d100162c9443f8d6b1ae6304c6db86d919c2048c4fa8db31b9a166436f86e506320c6c5bf8de9182a252c74d8eb10dd23e646df822f179a3a0c0f9cfc50a42294c4114169941e3dd2076caf70302018407681691f322c947e281f309de0cec4558de903ed0d1e3a58c090b6e1a1219fcb2f0262133c188c4bd096107f660a8bcd17f507ce4ea8af717d22b140c0806102d220d45928b2f026207cc26b86a108a212c45308a01141e282450985eb06ae16544e3841b0b8604bc1338079164d07ce0c08af700c203b40b48b2f1f323dd42908fc50b2e3a3c7b08b251e1635544a882d1001621fc6b58d73182636dc36c8b271b7e24b4670812313ea08bc19b835b0dca07cc5fd41f799c23a3c2cb8d5512a20b44592887f1ad635cc6098db7024627d46d98dcd0b32002c36c8c1506b61b947ba85211ec23c2c6df822f179a2fea0f9cbcd0e3a37a20b4cb2f11220cea076cbe914a501863108d55164a35ac43f8b2f02622b140c0896713ea07f47e2895105a235cc6098db71b6637342cc89a3106a3d8457b8f0b1f322fa45798aed00161b640f981691d1e165c19f886906360c6473c8a650dbe236c37289cf14a61d2c44581f718ce2c9c6df89fb187608bc07f833700c2287c51184ff06222c12030cf7517f62f346f487bf10ba0a9c1a380ed00c2129411f8191012e170c5ef43478632314a19fc1f317d2222c5768af315ee2fa45628181164a2cbc09881fd02d23e64548833f134620d42d386650d4a1a9c6338476867f0cfc46d85971d1e3f146aa895105a22c9443f8d6b1ae6) (ReplayFast.packedGroup 6 0x2cc413782711126015c59789eb01ea32cc3978b250e462c9a02bc89300ae03cc65a405784e22dec64e826f112601f402b80bb07ce18ec134893902e632d443482ad113e043c035807510062b3c2e0817d124e147432185c7124a1eb43af8089093a1a3c6374075913e2c940bd85ca80af01d402b407d86262cba03ac0bb0fc6224c1f989e307ce09c4137863b04d22bd403e80750bfe237203acc690f8e03d403a407d912602f438d8b2e80eb2eec03a872f164a050c593407596f6269a02bc26f0176224c138863b04d203bc5a6826f16620d642978cb311260fb41f9827104da18ec13487ad0fce015c597861f19160c644f58b7b01fa2dbc328808d00fa0ab40448387050a09ac63e80ad100a2c9c5d48074969b23740448adb196903be297889307ce1f1c65980bd1126009c138826f04d22c9c597831913d632e407a80ef164a2d343978b7b12712bd62aa8ce491bb2bd45c48b7b11b932d605e871b165d32ce05e8893004e09c413787b90f862cbc593831913d632e45dd8b25021e29c41454ca18bf219aa64eca7309693246484880496d30ccc5b44c7f964a068465f4993884a1b723e3c33b0f8d13ee0aa8b2a82032bdc47a899319e213ea077c0ef020125ae2ff896a96eb35ac5928ccd123e2dd20fccacd03f104e6401863902713176135842f0b7d02060408c5c989f2fb42e24617921a243c59487790c2d312e4b389f490e721cc5944a8f951e08dc2af4c3391ea1d1211dc8bd04762312616c5491275105e20b83a4963321a443783fe8803271c4dd84008c272c643098ac10e412ff6597814915cd2f4643484ae975f071c1234661996e2caa2d1c7fd0fea17fc5e8866088d32cc44e78a6a81cf039c28785a281bf29bc234409d81be02745d780b0862f2cbc18b84e296a32c940cc8b510335145e480851697bf28045608bde97f326ec4328b0a97732b0453984b490872ee4598475190861d425f3cac10a35240e481882c97731c6456385e495131c6c1ff49e594be27924c5c5c512832fb4308490b8982334a464c4cf09ba2cea438c8d107351f0613385cd113d1e1e3e487c30bc903ae0758b2a8de33d8477786f117e230b2320ced51dde1bc437a870517fa250231bcbf9047d145e570820117ce179a23dc243039b131c77f40eb8c822ca443889b512022cbc0758af115d6262c31b85bd02760732105c33b11a9073642488bd0626232446588d1119e23345948ae1039a212445e831319ba082c2718517151628f41af41cd839a2ca423d8517147a28d436a827717722c920e6c29319ae18140e6868888f722f4105c4df0f822c9436a820b08f6119a31bc0eb13162bc43208b29136a265c5978ae114e629c45338b25029218dc092812712160fe405d89290fb612b428b8a8b158230cc57081cf15122c9c48c829919321e1c3a5891b09d228040f0883119b930ce1cc8b0d0cca2c9c14c83de921719045978b27165229c45928149054e09da31bc5bd13a103ae48089b5132e21c407580e90c6e2632320caf7120219044cb890a980f0b6465c45a38df6168a5ffc09318652b461378269043517de4d18ad114b61fb42fb4bdd8eee1f8c3a14bc9964a170453883ac972f0a64134843a96fb29b44e2405d93760172554c113020a03fc5544b1795fe100a580c5f30cd527164e2846891ef2c9426b88f68be32cac2f8861294ff212c4248b46893b19ac595425184a2127253bc1ad08062cc24eec4270671127624e83e090c30a5443040f981f206745a745ef8bde180c2ee42bf9096277415f4a658a5e32ca4e8c8670f5526462d587e70cd907060e681c101611f5613585bb0fa90c1e1838d7d05a225446aa8b7d1afd0c366488b24802b005418640578fc6015a2aecbc916490cd619a855c8a270cd42894037806e2cba497c11719b5189e3138b2891f7072c66846098efe182242fcbdd1649211e4978b24905f0c4c597482d93a2211a414ca6516551f5e6658b2e8e5f18840c146d1996a2ca2341cca1165116fe38085be8c9b312c594463f98fe2cba2f2cb310bd22ffc2ef44bf897e2cc22a5c6ff14fd0fd62228682862b0c5441643ef8bca2ca21acc8fb10bd0afe07582be85ff225c32642fd90521802100ca77166105a600e80190365007e011801f036500a60148b2e82ab199c14c8b968053055459283f906320c6c0b48b3106360c642a7802882d32ca442e882e805305a4595802912020ab4368863f15ee21a44da89971319051657b89bb087a33ca022c4290735010e2aa8ac7010a25ea014c043158e1ddc0b482ad02aa2c941898b2b0da218fc43483f507de0c6c4c88145020e2bdc1f480450eda27542528a6b0bd225f42a5820105561cbc093878d00510806592802b125e091c1d5820104060e3a022c777055a2bdc2018c0680873b840b482ad02aa2c941898b2b10d20fe418c831b13223b340098af70b2e39e47478da919721b3c67089bb02461aec30082d11b6e24b436c86df0dca12ac0218ce1024618045928e79165635ac21e89f515f22e946078c4f1bd22f344a58f991f8a0d6474185811911010e2018b0a80530ee442583bf164a05140838b2b10d216f421e87d70eda03c45d2872509460bf40cb8647169e0bfc01480450085264657b88f5132213ea368c84512fd05a61fc81690e3515fe2a38539034505a604a857e82ab))) (q (q (ReplayFast.packedGroup 6 0x112c0368b25100601b45988cf11656265c4bf8af7164a18ec4c6890f0f2a2f2432d444b80da2c941d78b2b084a2c9c19d8405064a029c19d842500ae09bc1348b4706de0d1c31d88030b82154a1d7ca3d0daa119a1a3c9cf10620b9c3c780ff15b10c0e138831315490a2e3a58c090b6901b63f9806c82f730ec2f4413d820606745a84115848e093c593406d81762cc4597811509ae29cc66689670d760b4448f8ce101660bf46db892d1b7e002c36c8f991d1e029c77080571ec22cac73c859708361b7c37285c30b8216dc5ba822f066e252c74d8eb10dd204f403689a3132e3b3478584c7171e1bac77686f51e06292c40f8fc480db09c42578ccd12ce1aec168891f19c202cc17e8db7125a002c36c8e790dbe3a3c59585970dca36fc5ba822f066e252c74d8eb10dd235ac59784d700ae273c26784dd14e62c9c7cc80a71dc218ec036810f02f6119c5648d7d147a1d2c2a8826508de36a46aa850118b2161c7418c891f8901b659380bf014e09c4137826d048e066c046806d0e4603c2036ca4105e6130c0d0828b055e1c7c03682ed015e056c55a428b939e1d2c5198ab50a6630ec20f82ed07a108ae621868f04c9056e20f8b46827b2c9c138826f13d61c8c0784115964e2cbc138826f09c627ac39180f0814f056c053827116620a2c4e78ae1068e24a413183090f721efc2f280a704561fcc0ad8b3105162b8413883471252098c18487ff139e0d7c5be884913822afc24c845316620a2c4e780a7045609c41a3892906be2afc1d7815b15c2098c18487ff0606043c51b8ba316fa21244e0826d0c760454157844b19ba335c2e1813d0856066c156871f160e2902229c2930ae6300a1d7cb3105162b84053822b0fe6056c13883471252098c18487bf139e1ffc3d3835f14722e0c5be88491382231c5958429157e24fa1a3c0a704562cbc593827104de27ac39180f0857316dc438428b814e08ac5978b2704e209bc40c89eb127a03c2115cb3116562c940ad822b02b6029c138863b051508ae5928803139e2b841848223908208ac11182da85172cbc4018c6d04222e8c4e085c1023a20f420d83d510d2114a045c08b011a05ca132c7e31941098e4e78c2084232cbc26a831309c5056e0ad8b2683c32c9436a8c2882b707840ad80a704e22cc41318b2b017a2cbc4e085c11006111c30382651032138c22981e309aa2aaa0adc057014e0a2c5928849147a09c4137826d0c7609a45988c05157e2ae4570835f145a29cc64e810f042206643de87b902b50a2e4248a3d0daa29c42338b3083c307845988263014e015c13880bd1382111c3038b2b10061704597826510322e0c2298acd0aae1c0437f88b084cb2cbc434871b159e0ab4135871908561d42131c0a704e209bc5928819165e02f438d893d01e107861388057014e2cc451e811b022e2b844e784e906be07845dc891a849b041c3b642498da6159a100c8f1164907a6135850f1205060e0b18d54814f2cbc0f489d504e209bc136863b1662029c3e287bf15da2bcc545818282b72b0436981e113fa056c5958ad910560224648861f04d5060e5988ae113820844405826504c628e455c824d11da17ac08785c90d022c9c04b893105720922053cfc51662029c6d486cf19c2048c35d82d11b6a1b647cc8b2f03d2275402b827104da18ec5958e79017a02ec5458ccd123e261457080b31d9a0bf449686df138221245be859704022afc55c82110f7a1ee43d387ff0c3e32940c185e7164e36fc214842b1e16303c33c8501055a0cdc34e802712963a0c371858109562e3c3788ed5181a3a5c74789931266326461b82db06be28b445d86d319b9080659887870bca080430f877f0855084657089c110922df44058347049a28b4533810f114a1724408418399c22dd40c18c2283d32cc40f487bf0f922cbc5458b2513aa18ec5708aed15e60a2c1d786d5042212fc2e08642875f2c945978a8b13aa25d2108cae1085616ec4088b9f075e14ac111822b04210a2e0f487bf0f922f220f4cb2f15162c944ea863b03d203a408286d71662200c570854b0efe289c35e85e50bce15444f4828b09b10dfe598877f194907a65958b2f15162c944ea80570c762cc44018ae10ca22c944018c6d16622b84483890908561e542dd881106fe190c3478b3503d1194610085e70f861704321cb2518da2b84408837f0d1e1d2c4d08841052623c43aa8a6f161917262e18a730e7206422c4ca0117b627f2252c6cd0e4d029e0538777166112764ea8ca4875f210442743878cf6140434e40a7814e275402b82710c762cbc5458b31158e2b842f285eb0f7e2bb457983af0d1e1a441c384b114e609321d7cb3100ae2a2c05d827104da18ec145890715c2117c56387e313aa0ebc24f8ac1175a127451d8308893b2b0450089ff145a1b0c0878b2b04d620c457d8b9e875f12c45cd8a730bf209321c3cac10eba2caa145c94712861a1a126c9c1068e0d7a053cb2f094a029c43489d504e209b431d8a4106260ab40348c7116562cc40c88ac715c2170c3c384bf0f5610aa0beceb1185d050e12683ae81eb10942e440ef98762a8a03ec589048d009e053802704cd015e02b8b2f0886111452040579656224c138826f00ae1f243df8b2f13d603d403e8a71164a1c8c593407d8c1e043c03a8723164d01d61458b2480af) (ReplayFast.packedGroup 6 0xc841e245b5881e32f22d3c6e10dc62dac74d459f8b8229c437f87951376211443788bc862f2cbc26f83168b0f259c2cf458193821a322b9cb2b072a2ef4446453d92961b9474d84ab139113d64188a3b0b1113260d28746892f1c445e641f1905223442d38c4e83d707ac0f8816c891714ac64644538e3616521f8c123099102a605480af07850fb6425897887c735cc60943a781d20414089877f074d0eee042821b16110e964e78ca486f7301c0334327958e273c0bd42a187860ef44e3878c84b70c4c597423f8aa2125a10ec2a105522cea0d3c86518f1037e594880309e9033e6e58de0811b293c5288b3c80bf3a3c2cb8c1a8093012402f83be809f2cc40468271009e2cbc5458447012e02f405f80a704de09b4593837b0a7a15244f5893b095e138c213841f019e130c55a404f81be023431d804f0b82200c5f987a30362278436a883f0aa5037e05d8ccd12ce1aec168800b19c2247c05982fd1b6e1b644968dbf04da09bc02b8b27011a08742238097009e20fc31d88030b8206c453e87a30d0a288414981a7184608bc19b835b187608fc1228e8f143a282c06f89cf1f322cbc42580a71dc209c4134833b07760ef41f883ed07c6109c20f83cd07923c2c1938ac504b50c9e1938ac1134e03fc54a8b2a864f273c4ff8557067e0e9455a421d811a17040278c3b011a18ec401884b014e1e3436341af81fe06bc10e430388460f1c5a341458d9624aa046c02f164d022e1ab8ab2805f015c59889cf011618ec05d8573009e2cc4045802f139e211442580a70676023467383f1168e0f241e68327009e0234598808b0c7602ec67387e7139e211441f889b16561e7c0a287b706061542193c39b0b8616f42208ce7064e2c94138826d09ca043c38f819a864f051459543038df21ae2046cb2500ae2cbc05d808d09ae00bc7cc80a71ad60c1c00589670c0236dc36c8ce116ea36cc0d48dbf045e0cdc1ad8ee11e16131c7668fc502f9096e2638ecd1ec22b1c55c8abf1b521fac28086790d3a1b9452284ab1d361bac75886f5171e3bb47818a4b103e3f120d3c6c90e961a545be89cf09d230ec12282530c1a1d9423b8b0d15da1fec12d89fe811b0234053833b009e2cbc592884b04e209bc13689eb07da041c5a3802b048e0f24299408d9ad60c1c00580bb12ce18046db86d919c22dd46d981a91b7e08bc19b835b005e3e6478580a7098e3b3402b8b2f1dc209c42718a8b1f8a05f2017c04f164a212c053827104de09b459787f3034e137c04683c9079a00bc03e4233867618f20d3c0a7084a2c94138826d165e1fcc26f831308ea0cec0178b47080a2d4420681a682032a2c108408d884a0fdc5a3408b965e022c785808d020106466d485010b0d02366b58307164a21fc6aa89511ae6304c6db8ce1024627d46d981a9017633344198337123e36fc1c38a4515163dd47e2800b0db20d6c02b8521014e3d847cc808d1d1e3a6c3708c968203022c7858d6b060e002c592887f1aaa25446b98c131b6e1b64670812313ea36cc0d480bb199a20cc19b835b00ae1484053826f0fe62cac73c859712961b8c080824d13d504067cc891f19c221fc6aa8f6109de3dd46df838717f63f12045cd6b060e002c592887f1aaa25446b98c131b6e1b64670812313ea36cc0d480bb199a20cc19b835b123e013c02b8b311096029c138826d07ee0fc45a38b2f02021c9447b8dbf070e29147e28b251dc23b3426383c9079a1c9464d8e8f1d361b8425586eb1f32022a0becb2b1cf2252c0be406d8bfe19b2027c63b04da09bc0368191009d07ce189842506760b94202840d1569070e3f68aed127d064640187a313aa111c04b8191090e122c11f41918b8206c43a58a71060628ba027cb3119c2048c35d82d10c0236dc05d8b751b6606a4666804f1aaa35ac592887f10660cdc48f8dbf164e0e1c522800b0db20d6c597806d1f8a2a2c7ba8f9900ae14840538ee11ec218ec0468e8f1d361b840c883f91e1631020c8c1c313aa3e647ba8b271b7e06445398b2b03e616f420d4191964a3e643eb8b2b03e62b040c841c39d9a131c25586eb01173b347708b2b1cf2165c7418eb11d2e2e3c628406b811601ac1234191906a320a046cb2f164a137c18987d7067e130c1368271164a137c63f80a7084a0cec411802f168e0c9c0c8404f965e01b459280a704e209bc1368b27009e109426f833b005e06440158199048e0c9c046863c809f02ec67081230d760b443008db716ea36cc0d48b2f00da2a2c00586d91f3227540538ee100ae36fc117833706b61f9c7e2863b165639e41198a5f087a252c76684c702fa3c2c57b8ce712fe2fe40a28441121e070a017c33b06262c9426f842500d2040c52080a5168e0f241e683ab1936013c017832c83e7048c35d82d10c0236dc5ba8db3035208bc19b8e791296002c36c835b1656165c371891f1f8a33346b58b250a423d841ac844103e63c2c5fd84530ae71f9c119456f8aa209922b3c313132505f67b08e8f0b2e3a6c372817c84931554042838a8387265c20c87790fce11bc36081c30492326465644d993aa043c2458a2c88a7355443f838684bf097c34c8c08889710b459d4303964e06c4340874b0ade30ec4d0406d860601b45928a711656170420d4303965e09c418984e309aa2cbc138851b15822cc418984e30606)) (q (ReplayFast.packedGroup 6 0x11ae02b863b0875116e77082e28863130409885ca87db140404c41cd9d9a1abc0e643e7958e273c621829317da25721e8c87f16490f0e4b88c0c8783093c1e68bfe870730345c88b6b0d510dce37f8ade86ab2cbc09887d0868f2ee450042e795c23092048c4a912b10056434831316560d94592813110d20c4c5958395073616dc1498015087221a41898b2b02321d8464e84c0802b21a41898b2b072a0d94592837307360c6418d801505ce21a41898b2b072a0e6c1b2834706e60054048884906aa231a173ca75195231ac5958bb905ce16dc14943558b8616dc1aa8b2b152a1554592839505260e0c00282e702622ee4235871f164e31a41f388fa81230054434831316560e541b9834706ca2c941cd85c306aa16dc635829317e60014173837502622ee4244848708d6024438f43759062186c1e7401590d20c4c5958395073616dc1498b2b06ea21a4189839506ca0c6c59284d7165621a4189837310621e3c5308131096a29d4002839b0b8611ac38f81a1090e0c6c00a43af905609aa048c09107790dd64348b2b072a27c44f685f086e7286c50b88c686cb0e541cd8a710b721d821a3ca131412231a19eca3d19dd0cb67b08f690cb90cae2968297081a158a190c13110410c465628c66861b000c6534303938e26ec20242fd964a066c63d819885eb17e420c42f38b9a2032169c3190679042e42e810b04cd09c6042853e84db229c33442638d261fc44b5425b90d20c4c63842538d861d9a123cae1166108e631d80030ad108be1298b26842f130407e8217011213ea0f9c4cd062106ae2e0858082db21b4567413d965211042104115964a35a42e783e281ab24b460a40d3850e13b2066cbeb1649030e09889bc814b170c195841a80eb132c2698b3a8037243c2f7400396622c9c31d8057064202ec0018b2b04e2146c5978ac1009e271c05383130dba01ac26184e3099a136c0528aa504de09a403a87ad0e021bfc64c833b019a290432280f1021e030c08d811d0d1e006c33582e5060617b44be83ec81871d2c45a846680eb02ec06180030c76015c59582710a362cbc560804f138e029c18986dd00d6130c27184cd09b60294552880304de09a419d80cd148219140878074819b0bd41698b4706060dcc1ba8c108187000c3f940a580061fcc592406b915208aa034cbb10cf1000e5988003165500b609e8b248007000c4dd804e80072cbc134826f00ae013c4e389d5000602ec05282710c762e6424f86dd005a02ec02789c7014e000c5cc86dd01861eb403484df164a1e543e18fc504d209bc02b8321014a09c4136849f00d63e6426d8ccd12ce1aec168800b123e338405982fd1b6e1b644968dbf184608bc19b835b1e162c9c2908f751ec23b84339861d1d9a0334263833b0b5a39e45c2894b0a1a17cc06a40c38006137c5928803009e133426d826f064229cc13680c3164e275408f8119023a07cc123810f1255030e33b80d2805b030c0698a3b005903566d48c5881a7013c4e380bb00062e6436e849f04d209bc02b89d5014a09c431d80c304d209bc02b804f138e000c05d80a504e2127c5cc86dd09be2c94034863b005a28f4069804f138e02ec36e863b0b5a19943f687df1769034e0b680ff0a96034c3f687df1769034e3328c990cd6168422d8292818722a41158c8d17da030a016c26904de015c053804f138e275400180bb014a09c4136849f00d62e6436e80bf099a136c593863b019a16b433286690f621ea4044802d02e603fc0318a9514820bcc2aa8ac50146101410d838d0496103415e402d805a056410f8ad9042e14cc676817b05e20d5c1e8840501a62ad2066c0bf02da05bc0318a4105e60bd42028233168e0b9420683cb0369030e56387e313f6199407f8b94814b29cc5978a5f0b56137c5cc8b250dba200c379846f08620bac2a88089068d01a6593800304de09b40008b2f09b613340348b2b121a16a2034ca4100d2091c0f9407d93aa30ec25f4003817a096c13884b1165e000c052804f04de09b425e84c300fa01a4520407d964e091c23a8ab513760cec17240538f1e20c4595401b8aa2199c044821f156a2c9a001c053009e271c0538b2716b6030c0298b2716b630ec190804f04de09b4001801b004622d445b8a2b021e26b2001c0a700a602ec5938c3b13aa0c8402789c704e209bc136863b117222d445b89b304c627145198a2b147a30c40878551022a0f241198b2b00fa000c33588030e9606ac34540c387820cea029c33b014e013c06187a7064209c4137826d138e0f0c1e483cf0772025c31d8053117222d445b88a10d160ebc59582db0aa1030e67081230d760b4400580bb199a247c05982fd1b6e1b64066832100ae013c0538ee104e218ec06180d5105e09c45a240d580ae2b1405d89d50c761d5c06a8b2a81870d9476685211eea3d844e38b2f1f320c4c7e28b2b1cf21b7464c822b125a1b7c6d48e791656131c5938dbf04720cdc4a588ad114226ec2e28f0b0b5631644e54053964e014c592807d061a01a40bc81030186009c1964365965e0c4c5a240d5934620d43b18c990b3a0a4a066c33b04e22cbc57b83130962013c4e3840501aa029c1e180cd112e2b0405d87b104da0ce402b863b06ca0dbc5958c9904562b4425e8ab5164d0c861908271165e096c26a84e286432a2c597431f863e) (ReplayFast.packedGroup 6 0x265c371812702661cdc15585c3032a21940ec8b2b10ca265c09984c108ae0f2c1e3852f01fa0e2c41b85fd0e1605cc148829683b32b1c234840303b20cf42ba8562852f0a5c4644713932e18bc04486750cd91b8e39b8b270d0600bc57c4669822e046c328c11f07cd158e2b18b2a8c9737ac0018de88c17265c20181a684b3218c12c45ed92020b7a2e8c80312d9166640187131aaa0dca2a2cd69164a03ec2d287a08a7303ec10bcd69164a3384666891f0b4a085a28dcb271b7e140446f451791e61b8a287c50113dd14366e384f38a022c3a248c1cd0485101e73c8b2b0b222b943718640868f2cbc009800f026e0bca07cc4c101f10d063f18b0085e32cbc26f8b7680db1f8c0364177852a03f4260813102ed0b7e4cb865085673a142c842818b720d1a0e6c50d039909f61a0885484eb247c32f425990561c5a0a7c14f165a2c92128ca4d052507e62e081f912d908662608938842f338432587a0836b3b842b0416f942201dc36941538c4204c459288030f6504d605a8378822b0dcc08a8d5481f735a43344087988a1b8c03bcb6b1d2d015609d828704fd00e604a83410c1500261898b31098203ec004813b11ca273c10c8003067606ec310830d1656225c2068409050e015414381bb0626086419d830d084a2cc400185d10012188425d857b139e04ec07d84c10eee1f8c28b80390812103444b833b084a025453d807702a60dbc2d68b47077e021c0b782f10a722d9a01cc1b506261094598821900060cec2e88009139e12ec28b81bb0fc61ddc143830d112e2cac310813b09820a7401c8a9d0fd2085c401813504b229dc2f9855f04a2198a12cc7e30eee200c09a87d9080629dc28788250566157a10bc13b164a137c15380510b322a3c13f41b585be21742e68b250bda09d202acbc70a8a2a6c0e38c850a5e2be40da80550112085c59280050ec6203c279868f11e20a4a128c5ad010d086609d8219050e104210cc13b017e02f4179420f812614e412c824481f7151c15484db13b90026128857b00122f8449a852f038e06ec19d84c1084a0c4c22285cd148200e425d840704fa2cac3118897081a10242d5879f0cc61a5c04483c10962136c2668ab50432086c07d82810756083a128c4c10af62f8449a851a841f0a1429c8250801306ec19d857b1662109418987f50f4e275421c8445148212ec2038b2b112e16ac0a985cd126a0a74311875f0f3e17cc3d48b2b0b560aec24884f30806143c13588250aa21b540048a59148617f410784668f532ff459247a783761fd42bd84c106262cac4c985ab095e24d453d80890839002636a84ff1462002452388a482a729ec044841c8073054c01c47a18ab6238c1c3479b965e1c6c4494277965209ec5d982768b5b16b4595437386e6304c5c68aaf0b0d051e0a382890f051e1e4188b4a8ee70eac1c7476d8a021bc2033c40f00cd1d9e670891f0b491d96609887e8d6f163c35b4763884a007417882328ebf103c44b88988eaf26bc4c7898c86670ccc23b85e88eab2f8c43f4751825a31923a6c52f153d1ce60d0819d01e91cbe4e78b308e4f000c13f47238d4624b2388ca4b137e090c19646f19b7a2f8a242cb83090a2d12374cb271b7e14046e38c9e8247048c6098b8d155e3122334c65d1ae62e3408a8d5518910f461c3855b1aaa173c1e840d58d9e035230ac6790d461b6449686688a332da459841c58f3607140ea87a1167a146430a40b38cba02ca371ceb3171d1b867598c3c8da73acc37446bd9d6230f22d3ca450b4d1aee5228e9c8d57252c2d343379bbe0cda354cddf17990c1e1838db680170c1c00542d185a236d2351c2d11b6d19e6168800a8cdf2474337465f923a19e21c3c91d1b650dce4b3865e866b259c35d41238246197a04ec335070d026e04d809c83cf27540f341358ee60dca085c13502150bce1798b2e81a7034c59440e981d22aa234ec6350fa918ae3158b288c7b18f459443dd933e0f72300c9df0c0110c62188b2e83770c4c0dd433d93a60cf20f9c1f3165d030e0618b2486430c8459741af8d8606ba319cceb1661006e319801a874b0e94598414382862c9a292ccc116610926562824884a31494128441795a61f9214dc29b082d039e07480e68d3330cc59845178a2e2cc2346cc251661029653980a48d170aac04b868a874f27641d3424d83920932343c63b172d16fe43385be83f306c40fc467b8de61d34252467790d623fc416465190ca2412315c62b133100be4dd802e8c8b100c5fc42cd9ad60c1c16b86451bd20b3460a8c4b0ca1035636c80d48cd3305416640d581aa0b3232ec1230d7519466db8db30351033e5938dbf0a02033a322c00b1b6e1b620bdc9cf02f5190e0d18b4e8c3f2c9437f861e8c7b1bfc2bb461f964a200c5e4461b94e61fdc4f58b2e8c271aac595460d9d1e3a5c1e143dd919a1a8c30a41e788720f740f3835e8c031b5c4ba45ef88522cf453388c68bdb1c0c40645b994e629c42188b248b5302144bd4581953230e45a7456988b6090a2b1c395128215ca1e4c3c9134914fe42886128673137419c450d8d5e258a27dc13f0f8113b61ac826a869310a428c88c683bb0aac15387ae800f1fbc003408f902a09aa03bc077011e0d240ee8a1889a72ca43ca864c84bf097c24c44cb906a2caa24fc63915ee0172244c425065d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1435d819b0e6e0aac5938b2f0b86054c1db8f75024e14847b080351e1635ac43f891f19c2201c3ff8bd30cea19fc0bb8d551b7e01b4666809d0cba35cc3b287231892156c6e38bcb066e002c18386d906b6169c0908ecd0956131c6f4858d1d0a021c37686f50e0a030c595419b9f8e101a061cac71d9a14847cc8b2f16c23b547778bf1149626fc7bf8f8f0b16134419884a10b063e347bd8f690486116c0e68ae112e6184c4a4831301860d544c98c8d09b104863f185ff0cd62caa036cdbf10fe338439b8d6b0cba35cc3b28035100e1ffc5e986750cfe19f4593812705562cbc2e18153076e05dc6aa8c490ab6371c2908f751ec21c8c7cc8f0b165601b4766833b11223a3c2cb81951bd2076c166819b0e6e0aac5938b2f0b86054c1db8127139e2b1c01a8bd30cea201c3ff867f0cfa05dc5958ce10cba35ac6b987650e4635546248dbf10fe156c6e3806d067622442cb8e8f098e3b347b08f991e1637a40ed82cd182a169c62f84ab188a1bb437a8fc50bca048440f419b982a169c62f8fc70956311461f8132810f1aec04341958676066a090cee1107101b6595806d024217fc4d187e3125e17dc2658b3115aa18741ac89cf06a20c441358c5508ee094c44282b50e9505de3f185b716562cc452f86cd158e273c6218c17127e05c62ba81d507ba1262093cce10cba1cdc6b58d730eca1c8c6df8b270cfe19d448f8bd30ffe201c7cc8b2f006a3c2c15585c31656049c3dd87bf1bd2185460a887f02620edc5738e8f0b6e16f42cb86e502e21f8c2ff89a31322018459841719d9a131c59884ab15da3f140b8833b165e2cc40988ae7076e1f8c0ca8b2f0262174c0bb419588de19ac1a08265112e267c45183970e4a06341d4810f0762141c135842f052621142f78a47145d05c66aa8171199a144c2c68c5f1d0a18346228ed50dda3bbc5f88a4b06d2184c5f74171965e0cec0fe84c1081e05ac18d8cd882d72cbc65e84450e7d01b64d1806c824f2cac39b8d6b0016338432e8d730eca0c1c36c87231b7e2c9c33a891f17a63e6459780351e160aac3f185c302a60edc7ba816b1d9a131c43f81951aaa31242ad8dc702e233341a08bcb013a0cdc1ad85a7095639e474186bb010e1bb40938bfd1d1e16f42cb8e97181a0712093c09d1cf23a0c6f483ef0b1a049c5b081c482e32c9c01a8bd30cea2cac0b58b2f03fa05c418d8cd883b737a427941c59f8a3b3476a8eef17e2292c1b486b7108615a20cac73705562c9c59781530b86174c01a8bd30cea2cac0b5833b166219fc3ff88070fc606545e98675164e2cac59781530e6e0aac2e1816b0ba605da0cac46f0cd60d0444b80891146249439286a7031a0654083805714f62a220cdc8ab0a7601c40ed871a82ef103c0428177124906561f7870b0a2218ac1cb8873085e066c42288cf119a065428c419b8a2218ac2d5839710e610bc4228195160a19b42708725114506564d4899f0bde0984199417186762cbc2078827016a02e41bd416b965e1f8c2ff89a3132219ac03685ad098205aa0b2c2d31951051647e8cba82673b34320409597721d8201acb2b10ca00d457b8b30806b00d4595862f0cfe1f4c598403586762cac4328133112e00d4598862f15ee240433f898c806b04cc2078897165610341f5840907d20f940a28b3115ee1c945b9819d034218bc3f185c30cea19fc58583410cca2c9c48681210b5a08cc2bf826b006a0efc1568093012a1c7c176826682bb1b340c04145965e2cac099814515ee2cc20a2cb31164e1f8c3178897081e057439b82ab0b8604c40ca8a73031a043c27581450982273c20785c305561cdc0fa886502620654539818d021e13ac44b862f0fc6174c0b281070c5e17b41f583e907ca212c53f823306de012c31f8267166608dc2a6416588ce28a411e825d0ffe19d433f8b0b160a19945418429110a24fa0a2c6750b7a19ac563814482bb0574649414b8d962a52099c13315ee2cc2099c5c30e6e059409085ad02962cac2d581fb02661c942aa8b31132e18bc6728403121a243c4ef85e904ba05c429781fa82e3105c3618393152a20dc2958c8d18aa221443d820d042614fa099c555166204cc595899705561f8c0ca84eb033629cc0878ce50806277c59785e904ba105c36181c501120514238847d02e107ee595862f0fc607ec392838f011219d4042866a83f72cbc39b82ab0b8604cc0cd810f09d606545398b3102ca2cac2d58997029616b409087e3082e2b1c4e78469048a100c12e86c3038a02240a2838908e211fc0b841d99662273c29241c58c8e1e5c56084c1073a07ec4ff8a37038905162fc85f30e961d4c0a28a94826704cc096868282cb05940938b2b132e2cc40ec820510ca2b1c20b824504ba0954214898a82cb1f8c5958713132e2cc40ec8683047e17e43c4878b05221c9422b8391106e0a5c0b283e7139e08b214bc8650c210a4639b812d0556170c0ca8a7309d62cac5988865052218445f685c485230e5444d8858848b2cc429285e1121e1c6211fc9970c5e19d4336420393a613920fac13108a907665978b310fc62cac38989970dc61ef4093862f055607640d087250726115c1c788370aaa08340fa8203042611a44e78617080615f4077895d164e01bc12282ad14c2001416a80950e42099c01e823e83b32cc43f18b2b0e26) (q (ReplayFast.packedGroup 6 0x3a0c0a080c2840f2cac2cb8de9066a0dcc30a8e790e4630543558e8f166e28447cc8dbf164e1ddc7708b131ad6161c0618e83081a3a5c606841d14960da43bb8b131ad6247c6668de919c216343098fc506a5061e09884c10c7e18843bb87e30bfe01841ac8b8909a6191c151818719720c6c25641718a8e0ce2092cb2f0262137c189856702e101165958b310eee1f8c253803515ee1a0c193862f132e2194022812504da081c0ec829115ba2b5c21489bb07350116317832716621ddc57b886507ae17cc3f184a7006a0e5c1cf81d905222b744dd872d00890f5e5958b310eee0c9c3f184a7006a18bc4cb8b6307ae19ac1038865132e2cc43bb8af70fc626ec3058b7d0d2a0e6c4ef88cf110a2da2193c327103a2cc21d7c62f165610644cb80e70be60ebc4044327965e137c3f1813116622bdc3bb84a7055631fc593802d064e03d211ec621023608f220ecee1083911563ab872d167910c661d89b8883b1c5403b8eec881b3b8437584c680ef1af403b86e0880f0e545a4829287533a3c62f83a887df024c1e689aa833b18845ee4081881e0cec39c81a1033a03bc04083e487db0d5c65d43e98736230c4e38c0086970d2c2ef43e58ec60a12117cdd5045e374a1eec3a1077f0cbc05a845280f71194231807a85cf2cc44e782e687632cc43bb83a4875331146478086871323d4676437d965e135c21c843084c30984309437b89c62d1425689d509e90c0673c8b610b221b82176c6130d5906d60da8242859b3b342638b528523265420b42818132184a130c58717c60fb211bc95d0e960e543ae828119be2e1a110c47d0c85077e3f08a5f094906fe18d812e8243338409140078c42001a005cb3115c22ba2003cb27000e2cac01a87e316621ddc1ac85bd178a170400580610c3202de0278af880171ddc5958007134617fc01a89910ce215c41cb8220800f188459380b7046e21fc2e08d6b001616dc5e285bd0fc600d45978b310eee0cec7cc8fc5098e3b345958ce10cba35cc60986a30db2001c5988bc50fc600d43bb84a7009e2be2003cf0b112206546f486190bb6077c5be877702421c1c3858693000e06fc62141df9aaa31242ad81a9182a09840ef8b3084c30d6c770817c816f08dc59880350b862c9c3bb8b2f09821f8c0fe840f067602dc0b5831b19b102de2538029016e2dfa11bcb270b7a08dc5958b31139e2b1c2db822b17da257411e874b152a1b0c14b8ee10c163c2c7b08ccd066a21fc2e08d6b1ae6304c35182611aaa161c2ad81a900161b645e2891f165e3e647e284c71d9a0a440278de9182a0d6c67085130b4e12ac37586f5103e292c7818eed1cf2021a148cf0b098e099473c86df02fa305457c8de8846f2c9c01a87e316621ddc11b8e8f199a0cd443f85c11ad635cc60986a304c235542c3855b0352002c36c8b2b0b6e2f142de891f1f32165c7e284c71d9a0a44027846b1bd2129c60a8f0b06b61b942558ce10a26317c62286ed1cf23a0c74b8c0d1daa3bbc1664291806a1f8c5988777046e3a3c666833510fe17046b58d7318261a8c1308d550b0e156c0d4800b0db22cac2db8bc50b7a247c7cc85971f8a131c76682911e1639e436f86e5095633840fa8b37188a1bb457c8de90bb6144c7418e97181a3b5477782cd9e06292c1b489590486116c0efcae110160a5c0ef84e8852300d43f18b310eee2be42534261964e00d43f18b310eee2cac2db82b5046e3a3c2de82911e1617046b5800b199a0cd443f8d7318261a8c36c8bc5123e3e642cb8fc5098e3b34130804f08d637a437c8ce10b4a084c0d48c1506b61b942558e79166e311437682971dc23bb47818a4b06d22564121845b181a3a5c0618e8284c300d43f18b2f16621ddc59585b7056a16ac19d8a5f07ea23ec57c871b0bb6117420e844d0be6098214bcb31139e0a5a15aca5f04550a5e21582e68523182c37c830084cb109418984ba84c320ac3bc425d985613ca12ac7e9168a1d72129c3831da9091608b8650847f35cc3b24237846e2cba11ec11d0add08de0988ae6845b1ddc5984221964e2b2c3bb85ff0fc609ac3bc86bf076210ec4f3837d021e2eba061cdbf01862c9a109c87f0ab5083667081230282197439181f510fd08163918615182a14f2053c2a7014e09fa0fdc77715ee1cea0fac55b0dd100d601a87771661076e18982f083ab303437041cd8fc62bb4561893e838b18bc57b85ec833720d43ba41778106093c1104161933e1262093cc5f0a2d021e74180868187156c286406d8ab630aa01ac0350e6e35ac15585c3165e2f4c6708b271b7e19746b987650e46049c03687bf1bd2185460a80c31d9a21fc09883b71eea2cac0bb8b2b024e01b43dd867f0ffe201c3f186cd030205840908b3082ef3554624855b1b8e13cc2d384ab16622cbc098833b1d9a3e647858e791d06021c0bb831309be22444c9817082ef14847b08e8f0b2e3a5c60681331f8905c65a2806a8243297c36687e315da2b1c4e78c4302e2305a061c1270e6e01b43f180c30c922caa061cb2b00c22cc2036cb270cfe01b40278af880db1cdc6b5887f164e247c6708035100e1ffc5e986750cfe049c1558b2f0b86054c1db81771aaa36fc0368ccd013a19746b987650e4631242ad8dc717960cdc00583070db20d6c2d381211d9a12ac2908f751ec23e647858de90b1a) (ReplayFast.packedGroup 6 0x3dd43bb8de91dc2037c6b58d730eca058401b8b27008a00b459889cf165e051457b861714d505867b08a95146e28e40b0877715ee0aec30b886508a905867858fc50409057641f88cb05b50516207833b00f20fd4491871b05b216d207ccb31005a011459789cf01f20cec4488af70c2e29aa07cc63901f100de0168b2b14be20d4330402d805a01145978037067622446708d551dc237a47cc8521028a048c4a88e791eea3d8478584c71d9a3a3c5958597040a3f1201bcb31028a2cac4e78835158e257401b8a7106b2273c3bb87e30bfe268c269864d125e15ac398892a806f2cac59880370fc601820a2cb2f164e01140fe813111c2336201bc5211eea05147b0802d1e1600dc2638ee102c23b346f48d5512a22cc43bb815d16561c8c60a82071dda3c0c52589bf1efe3e3c73c86790d461b6422485971d1e1b9425586eb0dea1c14670887f162635ac62480c31d06017c17182431ed23dec7c6859309a20cc42508f990b0505860168b2f067622440224145805a2cbc01b804519c2131c7668de91cf235544a8867916621ddc0ae86a30db21124785887f16563dd45938ee102c23a3c7e28a030dca1c8c7cc84ab182a1bac1038eed1e06292c1b486b704860b8c02f8e83018631245898d6a806f18845988b2b04260d6401b8f611bd239e46aa89510cf21ddc0ae86a30db211243918c150d5600b42908f0b10fe3dd47cc8fc5028a2fec04080c31ad6161a109c02d07da01144488b2e806f18845988777165600b401b872d19762cc43bb89cf06a22b7456b8915082e10a4022840f165e13041f68131000e03f44c08401073621a44134037965e01145938313062a00dc2218cd882c30a4407cc63b091102063ca8576805b2cac598877715ee18e439680f901022cac07c802c810321944dd8b7d02c2273c5638af70eee11a40ec839f08520e6c2de84030d862a5451b8a0514160d22016cb2f09be2cc45638777139e2bdc022863904260d2c593817b02c204c4040846903b2243c486897d15ba1084016819705560a9415885c3053e1e345a189ab152a0f1c1e58535122503e65988ac70eee273c57b8b2f008a2cac31c872d04260d2c593817b02c211a40ec839f121e243456e842101f226ec4328429000e0e6a07cc4c1026203e426f83ef10be0a142af83c9085a108c291852904410a4609880f9081e0cec3b1888107ca1f343538803053d084e31c8af700b9081e73c8b2b1d1e165c6234187867608442128313082623520b3ce8300bd05962e185c1076d0586577829082bb166416b409181320bb2022c091166201140ae816105462cbc26b82d302ca12b418d8cb9164d0586595862106821a4415a415d96562cc4022850901221f8c597815d01220df20aecac70d9a04c40b086d102ba0aac0d288f7164d058652f86f90df622c2022cb2b008a0a8c59781310c42024426b8b3106821a441be8b2702c2043418d831914ea1dc20b0cb45045501165958091164e04342a48b2f026221fc022833b098e135c59887771e161f8c6f4823d158e05841be8e79030e05840228f0b01222cc41be8f61098e3b8459783130b2e37a46668d5506e60cd430a8723182a39e43558e8f166e284437586f51f3221fc7e2814101863a0c02f841d149626fc196824302ce0b8a0c3c33f0962273c5a284c31f8a081c26981870dee22ba103c82b1166218c1ca85f0830f3d8477085971aaa0dcc19a86150e4630543558e8f166e284437586f51f3235ac03085871d9a030c6228e831dda017c78182e30e2105865938de9199a0cd46aa83730e46305404885490c2a36fc597813110fe0114263891f0c422cc43bb8f0b0fc63b842eb819d1ad600b42c38e8f018633842cb86e518be16345088e850c1a1bac20e8a4b06d22cbc0228091164e15240988b310eee18843f185d7033a00b47858ee10c261584121858f02c20df404841619f32239c7e2412589321622048c007166201147858ccd1bd22cac73c80911ec2273c5638621047a091446b816115e63e64092839502ce061c2d58a5f0f0e305c15a806b0aa228dc51c85d90ed2256a0c3c4c71d9a3a3c2908f75066a3b846aa887f06e61c8c30a8c150dca2cdc2558c450dd63bb437a8f030e0a292c4df8f7f1f1e162c26883290942160c7c68f7b1ed2090c171805f1d06050406141618c422cc404889cf1cf22cac3bb80451e161f8c6f4872d162618644038187040e297c60b81cd02c201aa103c3351ad635cc65886150e4630543558b27158e1ddc0bd86210fc61d0c59781310a423d847ba8ee11aaa21fc2c380c31d061aec0b7840d0dea1c14016805f083a0b8c5258243137e3da47bf8f7b1f1e3e342c984d1065212847cc858282cf08f412283950c421f8c2ff89a30ffa266c0b3806b00c221ec5388b86830f18844e78777134620d42fb83510baa0c4427e40919b7e2c9c73c8b2b166201147858ccd066a37a45978ee1030e142448f85a31ad63b346b984c719621c8c30a8c150d5612ac3758ce10b4a084c6e384f31d06021c7768f0314960da47cc8f0b02622b9c7e2805f012100b619d84250d4e00b42af4187964e39e45958b31008a3c2c66683351bd22cbc7708d5510fe04c41b987230c2a30543558f9915ce3a3c2cb8b371422081c0c38ecd098e31143758fc51dda3c0c525836912b2090c1718c0d1d2e))) (q (ReplayFast.packedGroup 6 0xca40ca407586761894073813b174a2a2c2a489eb14820be415083cb078e14d403a84b885bb146c3094277902e2c92112c277165d02b6594813b098214bc4b7828701fa071c5f2843f082208945ac80bf05ba173427d8481068a0c64056873484ef2ca409d84c10a5e25bc143863f04ee2c9c0e38be50822089405f84fa860f1a3c33542298b82188c4dd822881a7015c06942cb96520a1c16542f589e62c9a114ca851111034e59280d30b7e29c429781c7050e25bc5f28b6f00aa08a4113822509f6170430f831b0c160cec25d83ff138e0dbc548841a81a714bc59481c712de034a176c4c7053d045619a811485d3292c1b481fb183e08360ce8f8f041a0ca2171c307125906667478e79166e017c16440a5814a0662164ce83081a107411b42bb86ce0d3c11542b9938e26ec19740db87420e3a032c0db00c90ad615e88d907210a96174829280ef1af41528076856328440b782a58b2e2852122c19d04890a7e3768b8b046d0a5e43f83e2852321fc05842698e1e0882107c19d041d084e37a82070e0a21340ce8a4b16ba084a12fc1950651077e7b481de84a33a3c3728c8f0d5500b65958e790059091619882439f1e083211dc84d046f1bd4525822b8e0a2d74110c19d04273e3c107c329041b162c0ca420986c23c0416442059dfe0d8a0fdc58f0e1107e62c78f8083e326fc38441df937e3e020edceef1e09073677686ee83831b3c36d41bf8cf21b620cecfc50d6506567e286b482ff02242ee417d83f22c92046c6930d2a0824348868f011a09420b8c85b07d105ae5ce83dc826b1f8433d408181022ca2009c013026900de2a38036812b025459441678262242a0b2c1f11655008e011876282c318dc593414b8ea22ca201cc1cb0071051e4888b2e826702cc33740e789860caa00dc77d0035037e0a787ce81670dcc1c3407380e6099a00ac015165d02c60598c1280c712ac376405f965639e40b3401580120054598877714a50056004805f002a0c4c59882e703f60d5c447405f881e037c004846108862cc417381fb06ae018c18d816a802b037c004801500be170c00383b1037e1144209837880bf338432e867910fe002459588171ad635cc60986a30db2165c00a8f611d1e14842078ecd01be039c7cc8d55189239e42ad81a90dbe1b942558b311f8a0b9c0fd83571e1622ac1fe8de9082630547ba80c3040e3a0c02f8132802b00244e080df165602c400385bd006a1884598829710162b1c19e8014816327044348b2b057221244ea807b073608ec53688cd11962cc43bb8ac715c20f9c2f2860503822bb4058839d04be2a0434d40e7887a297c366884913aa01ec5988297182e281c30440df83b604c459580091092051c0048b3115c204c4595886903b22bb407386210012270415c884915c2052c003803509ae202c06f414b85722df44e78ac7073608ec466839d02961bf40d881c10ffe140a0a3c92900f613bc00340e780122124098890b0b72001c03d40df81f2310a04acaf3100e186203dc9c1083501c64e088c480d70e6c2e488c680c701ec2e6404f88be134a017c2f70ab900b6741805f1da9009e3008c5c801300b45978095001211442278c53164d0026598809513aa2cbc0168149004e0024003804f165e00b40a4802f02ca2c9a027c04f02ca2c9a027c1870d9a2b1c3108b2b056a279411e8a5f152a07342d5806b048a0e5451b8a3910ea14541cd402f966202544ea8009158e009c0038160801302545978009164e00b402b844300e2051a004cb2f012a11142218bab005a015c0138b310eee27540a48007164e0024017833b165610f4027875f112e02242f9846f14f61c6c1fd87db138e106c41f88450aa209ac3bc86b8809f0ffc18d871b10ba00e2017c02716622cbc003802d164e002459589bb0c5e219407380df0735009e597802d005e2cc40bf8ac7164e0654153833b0c4202544ea8149165608f40ce826904de013c4e3817103be35544a88679165e00b40178b27032a33341b986a30db239e448f819d19c20e1c0d486df017a09a4595818702fe3c2c7e28621098e02540a48ee10946009c7cc80630dce3b34106817c83bf0c0c5a088a900d60f9c3a58bed000a257c38f820f19c506760168af9164d061e001826482ff00b4593805715f100be59387e316621ddc57b802d0c4211a4487890d0fb200bc57c414b8e96052c1ca4165851202ec3c141618c5e2cac1d78a5f0b560bd44e6875d0df205fc0ef41458606013a07ccac1096902565988b2f005a052459382a7012a076c59740958e9e2cac4e78ac7005a2cbc31080f9029208f4122809519be13d4035855110ea0d04639409581f22cac11e8245139e2b1c0168b2f0c42052404a8145138e1b7419d82ff049a27aa0a2cb2b03e215cc5f68236812b0ae411e822b048a025207ccb27005a015c57c40df96fa2bdc3bb82bb139a2334467860b0d26277c199404586762354014832e806f0ac44ee402d867600dc0228b2f16622bdc0168b2701be114422781f70b69037e597802d008a2c9c0fb84ee806f0114207833b165e04c40168187165600dc06f8b2f008a00b459381f709dd037e20981d90802288c50f841a806f2cbc098802d164e2cc40ce8164805b188401b8b31139e2cac01680f919c2197429086cd158e165c5be8e8f098e3b347cc87e11cf2) (q (ReplayFast.packedGroup 6 0x4765958b27165e27545988b29023a06e43128a8b15c201bc5958b2f06262cc45638b250ace09520dcc265165d01be11185510ace22a414986050fd211b43f887f9138601ba08ecb2f06262cac593891f19c23e644ea8f0b16622b1c7b08deb165239e466683350ace09943128a8b11523dd42908255164a35a408a85450d4606a409d81bf0dbe30543558dbf1b8e125c74186bb02de0b245b083ed055e04742fc81b9113202646aa8bcb0366008a1f6cdbf05260dec3c38a731aaa30842c68ac918762ab4087876a84ab22a45978b291232052426f829904a90fa67b08f750a4206621f2cdeb1cf20cd405886a3037e112405981a9182a1aac7858dbf01863a0c35d816f05922d842c6814b1ad10f8e5928ccd066a35ac14b82a1123e33841e88dc707422c3a1efc23d100616121eec23d177d0e6e6aa858c860f17e418343658ef22744135411990921f8c11e89c1024a01ec1cd8a7310d204641bd829285ff29c45958365080e0bfc0b243d78c260eda1e6cccd1daa3b5c7668613066202646aa865e824b232c1ca8551194101ae42489c1054e01ac58281070c35046608c83090c4222a43ff8807135221e44cf887502490b1e77084c7058d0f266e38496850708741418b3a878733341e1891f0b190ede357847a8763131c5c543af898e1bb2094c0f702510e2e5b2838f19560e2a1cfc287073d0e866f4864b15f10e7e0018b1e85830b04149439d8e921b243798180871b247c6708ccd1b620a4429c437f98da0dfa1c3c9b710150dfe59283df164d080653984df0401008600c802080df26c44a784991341008659380210ed62db4037437785421d5201bc4dd006d0d8e3c089090bcd0d866d48b271b7e14043aa809886bf10f43108af70a22182a1a6c57b148209921a5c90f17f10a0614081b4866f0cd41b9829713ee3552169cae115c60dfc3c089b71202332215dc05715f1020e2978083079a0cec1c641f99b5230ac0fc42b186420c4c59742a385a206fa0aac9a30bf61a3c0aa4089906e0224490838c84eb3b8476a841d057506ae0d98274804f009c30381aa80d333340344275999a338413a42a1999a1d9a048c091166101a6670891f00d107e664f876d066d02b657685f681232cac5928817012202b4595834b17d207e46f487c90f622b144d18b250b7e200c31085c114e2187c4e783490a3a249c2f585f50ae228843338673083507e604883311aaa2cac0568e8f1b52333408a8db1066a0b4449686e9164e14046df8dc7123e33840348ba118be017c73c8e83083a06fc1ad82510562103424f8f0b14960da47708b250b7e165c6b488030c4217047cc8b2f0132184c76b8ee906be08841a68169003e16cc0fd819d0652065419d83ab0b163e3c60f81f91eea3da42a4861f06b23d84150826b09820b4c21c848f054604fc2e5434b812202b45958b250b7e187c1a589270e890d7e2638a0c86a7096462e43518f2a0d221a5c77f0f020d6462e427985263374302862504f210d21a4cb2514e20eb427642bb9dd20aea1a0ca71139e23c219ecb2514e2225219ccb250daa0dda056c0ad165d0cce7b481f903e2067419489170329090e19481f9048508661278a64815b35a46668091066235542c38b29050e04ec1998521164e0cd46d482d1022a24b46f58c151d1e39e459b80d504a22cac2cb8a111eea36c45928ce1123e205c13b8ee100be3a0c206841d01a6184c63183691f3208ac7b080ad01fa0862199cb29164a0ccc09d82870b822c9c0e3843f1726104415582a900e90cce595881716490cc6595883514be1982048cb3101222cba188c62110060c42196c9bb10ca196a112c5bf15ee182c3bf8afe81232c941128091165616fc30f860a862b0e9c3ec86550ac502465928ccd066a36a416881bf022a24b46d882250122131c7668e790dbe3a3c59585970dca12ac1958ee10dd63e642908f751e1635a4593850119c2247c2d28dbf0dd2371c18a82071742213402f8ed51dd22834174432b94e2273c478835f14762e8a188c6050d1e06aa13ac91f059d09167b581f90a420912069cb270a0236fc6d48ccd04ea0262048c3111dc2131c78582251d9a3a3c6d48ccd022a36c419a82d1125a06fc6b48b25165639e42cb86df0dca3e6425586eb164e36fc37485011b8e081c4268a4b06d2338448f85a5062a2e8402f8ed51dd2283411080911e16292c1b48f99041a3d8416980d281231b146f48090864f3d8411b431597c6238c32f42219ed607e429081fb04410c46592881716550be6506820f9ed207e40f8820f0a423e3a01cc151126a290401c424583f6091213bcb2705ea09744718132830b06145924225844a2cba0f8c52103e108961128f61066a36a41688115125a37ac60a8e8f1cf22cdc7668b2b01aa09442558b291b622c9413b899710ca05945938501038e170431189bb02760b841658b9305560aa40d888db1f3236fc6e38b0f00be3a0c76a82f9102e2caa17ccee100ea103420e84c71dd23dd41a78367045508367b481f90a4207c41064277844a3d8419a8da905a204544968deb182a3a3c73c8b371d9a2cac06a825109562ca46d88b251e162c9c28081c70b8204ec5c9843f05960aac1548dbf1b8e2c3c02f8e831daa09dc770840d083a131c77486f5149628347b481f90a4207c47c780751eea3dec7c6859309a2) (ReplayFast.packedGroup 6 0x2f20a4cb250036066c00481990662131c7668e79199a0cd46b582970d4606fc1508ce1123e0f440d486df1d1e2cac2cb86e509563b843758f0b03722c94153814909ae23e402a8ba502c627ac44e41b99eea14847cc887f057607e47b0821283372c9c00d8b250292029c1434199830e006a0b2c20500dd055e60285e082970d1417b41018a4e0f82076cf61041d01a61eb806e8037006c034809102962c9a05fca610fb502f654584ee80d32ca41438b2f027603b4165862504f60aac5988101139e01a41c3837f15c21d2c05e814b164d02f65928849134101a600d8b29165e04ec16581010a423dd405e80bf05e63d847cc8deb1cf2333419a8da905461124168838d035230543558287123e338407683f907ee0fac312827b05562cac4cb8ee102ae2c946b482a104ee3a0c35d816f081a2c9c6df850100d202645b0841d069e08ac631886514e2059418185c1036206646b48b2510ae22543524199872a0a4c41f8b3882af052c593410b949612a408540ed803603b4048814b164d03b600d85211e162ca41438deb1cf2333419a8da9054611241688b2b02ae2cbc09d82cb04f60e3431280bf017a0aac0d48ce1182a247c3558b270a02052c5928d6918da0a8413b8e830d7605bc0768ecd010e3e6417981011ec23dd41768ed515ca02646df806881db2c9405e80bf062604ec5988ae1139e268c4778ac5106a03b463a82f3020228041118b4504020a4a0afc3b7041d055e00d85211e162ca46f58e79199a0cd46d482a308920b445958b2f02760b2c1c680bf017a06a46708c15123e1aac593850102962c946b482a104ee3a0c35d816f1f320bcc0808f611eea0b2457280991b7e01a20aac1b5025b292c085c36900df307c134401b80de2c9c014801b16522dec597813b0c7e12bc2228a410595041e6b4891f19c233342c683c1155903e66df8ccd19c202cc1e440f382d2007c119406f965603cc037881700362ca45978347069901be00d8b29164a04b45938b2f160602fc05e85cd00dd03ce59585971dc2006c2908f0b1bd62ca473c8ccd066a03e45388b2719c2247c59784c102763e6431f82cb0c4a02fc05e8a4116aa13ec179810b01e621a40838e8f1eea36fc6b481150a7208bc6e382e30c2a2c3c64f86e51d06017c59b816f083a103417484a9036a168c0aa86131aaa321c2c6412b867a0ce464540f980362ca4592812d164e2c0c05f80bd165e1734037c12b0f35014e598892706e2187421885ea80372cc44e78b3100a6006c595806f132e2b1c5948b2f0276188c07c8053165601bc311801b16622b1c54e89b702ae2cbc594813b04222a2c16541578cd219dc5708399166a1dec2dd827881f321944da825901f205945758af108be17040ab88eb07aa1b2c1398a9514a222945b888010e6610a44f9411d9d9a19246aa401b964e2cc40298b2b00de006c597811d165204ec4dd85c10052055c0af8b4514e619a4590415f96562cc4029899710ca05946214157860e2aec0d8411d8c4a0b2a00dcb31139e2cac0378b271652014c3118b2f02762e4c7cc8b31098e3b844cb8ac71bd639e419a84250626008c19d81f3023a3dd433482551b7e35a408a821705c618546e38c15092e1aac74186bb02de1bac4dd85c100362d1426d8325168e0f3c15e815d051e2adc2a9401b96562a7448f8ce1132e2cc45638e79199a13d43ae801b17aa08a41cd8590803714845988669153a131c4cb8ac71ec213d43ae855117aa17e400d89cd04da35542d083c304ea3b3447a883503362d5c15f83cf168d0476597813b062607cc19d842505f6152426a8147168e01ac26182a914b903e6598825912020b7c31686290ef6210a037cb29164a2c9c153812d04f60a1a035cb2f067622bc18983cb078e14d40a3405396622cac02980f90cd2091c4e7806b102e2cbc132862500dd01ae59880f9139e2cac3348b2700a6117c08e8ac716522c94153812d160609ec3128299060e01ac5928b29023a1fca035c259024a01ac4348867085e2e0c4948c5503ae21d445440f99656014c07c8817023a2ca4597813b042103e6593811d16522c94153812d1606055c13d405396562c9c7858f611bd639e419a8f9901f23dd429080531d1e165c0a58115042e1a8c0d481bf0dbe30543728b37142206642808b0f1b7e371a029cb3101f2273c2908b2b0cd23dd45978b2902762c9c7cc891f19c204745638f61199a1fcc5f3856704ca014c6b486250aa20a84454826d07ce16ac1578d5507ca06cc01140f9966203e45958669166103e64e78b2b164e057c5978b29027604742e08b31158e06e431280bf017a03e4347830705321fc43fc827b05561a2c0d889c7176a0fec61640f996562cbc594815f027604741088b270372189453885c10a922cc41ca80f916520a1a07cc27b07fa337c07c8b83170e214c24783f30d221a2c1dc43fd85562cac1ca84f5188615442a988a90d16271c36e886902e10fee34f8a9483732cbc165415f964e06e20abcb25054e2cbc47b84d702be055c25c847913d50fb63b789ea823b2cc408e866916550476595811d07da205c5938b2502950fb6595811d0b2e3a3c593891f19c23e645978f0b1bd62ca473c8ccd066a0fb4545814b022a151435181a9037e1b7c60a86e5166e28441f48501161e36fc6e343ed965e0b2a0dccb250295)))) (q (q (ReplayFast.packedGroup 6 0x249c0478056813b3dd429089cf08b229c404e89a30bfe0d64493808f0d1a295420d878d18760f3c548409d898e2cac2cb8e8f1cf2333419a83730d4606fc39186df0dca2cdc50886eb003608f448f8ce11b7e2c9c7668207109a292c11b83691ec201bc07e852f0952017c07c809d1bd22ab4143817680af1a34511841a808f2c9c2a480691dc2131c59580950b2e3a3c73c8ccd066a02246aa83730d4606fc39186df0dca006c0188009042e1ba459b8a110dd60cec59288030b8208f448f8ce116623e646b48dbf1e163b34103884d14960da453880471bd204ec052813b164a29c421c84c10256015c5e882fe814b3d8410684a900be027443e8c87188621a424240479d9a131c595801b047a188448f8ce100122c947cc8d691b7e2c9c7708ccd01f2017c25482210d8a1ab430981070b1a1a5c55685d1138e011a04ac425062601a400d8031001235a45928b310eee1f8c73c8ccd066a02246aa83730d4606fc39186df1b7e2c9c7708b2b19c2247c310823d0ace0994454864b0006236c60a80f911d21aac74186bb0e0605bc20684c70676008c202809506262cc45638b2b09aa084457e8b4513aa1d7204acf7501062cc43108009164a1f8c0018b1115da1ddc04a848b139e23a438086ff158e17544cd8263124e0dc402986950d1a2d1c13584771096295c5348a2f02221ca415b40839cf23a0c7cc8f0b1d9a021c4268a4b046e0da40378f61095220345b084650b1a020c0d9403180d233340448d5506e60cd43918da91b621ba459385011b7e371c670891f0cbe2e8473c8e830d761a8c0df86df0d5605bc2068f0b0036029400d808900d236a46668d5506e60cd43918db10dd2050459385011b7e371c670891f0cbe2e8473c8e830d761a8c0df86df0d5605bc0188f7500d635a4290840d1dc23c2c59584c7030e008c6f480991f320c04572884d0592292c7b0836900de03f40da82190355029602f8091083a3e64525836902023e642808f0b02ce3d840528de90132184c07641019eea0fa429082bb00de37a414040ed836a0cca059c8030b7e17041ac835080d7148473c8e830d762c9c7858b2b026221fc1d0851b15ca3e645738f61059100c6593806905f613542a4842506260cec1328a79080a00c41b7836d06d62d940a5824b17ae04fc23a806a814f040c09440a5817a2be2046c0e7164a135c09886a70149009e4018ae1139e088c1a082590aa2009a03bc3b702c501a600d806916620cac0348b2b102e006c0348313084a170426a8b7713aa0bec593854916560cec0c382650c42200c4088693166216fc12c89c108822af4223878d11d208e44a6895512a6181c1e287ed15e612fc1a98ab9074e10a40468375174501a66df8b271cf2333419a80891aaa0dcc35181bf19c2247c05981a90dbe006c31081411e162cc45928d6b10fe02740fa8e830d561aec0b780771eea148457080b11d9a131c04383af014e001c17381d91f3225344a286810f7e37a42c68b611daa0ec414f8a4b1ec20da41588068814f33340448d5506e60cd43518ce1123e02cc0d48141164a21fc0fa8e791b7e2c9c6b5809d003601dc0588ecd010e3dd474186bb037e1b7c355816f02623c2c6d481910a02029c5b08de91daa0b3c1db8f9902c501de73c8ce101123554666891f164a21fc6df8b271ad602747418373066a1a8c05981a9028207d435d81bf0dbe1aac0b78131003618847858b311656135c076823d1f320df47b0813500be01dc1d786f510fe36fc593809d00be131c0538de90b1a184c76b83b114960be40588ecd0d5d03b67858e7919c202246aa8ccd123e2c9443f8dbf164e35ac04e8e8306e60cd435180b3035205040fa86bb03220c045b081010c263b5c6d48b2b0b2e3a3c280801b0262029c6f486b103b6292c0df86df0d5605bc26383af141a0da47cc837d01d904d656381310626159c4e78b4511521d72053c287014d04065928313164e04342a4830b06760b940738b2506261a9c26b8549026200dc10884b1067e120c29a8823156a0402027c9cf15c2088c3bb83df009e0804334813b095902c65988ae1139e2b1447784be81132cac598801b011205fc0a48ee10662131c7668e8f0b2e39e4666833519c2173c48f80b10d4606fc284833b026a24b436f86e509561bac0488b271f323b8478582a7001236a402a82bb1b6202f47b086e91eea081c290823a826b188459587e7073a297c2d5823d026a049441885f1089a21a444b814508b905fe0448b310a12006c0c341498de61f9c1ce85c106222e8c4e08149072a20f445f84e70d821cac0c041498c42170412c89c10866181c1b240a5867610940528b24811335ac15080891dc20cd459282970d4606fc73c81491bd2112400d80091b5224b460a86ab06623b3425584c70dd636c47858b271b7e14046e38755161e0264741808716c221342548a4b06d205fc59280e702620cec26f84250d4e14847cc806f014a3dd20bfc6130d5a1b147cc8220814b0bec0868b4704661bdc24d812881132cc400d8621165610f412c844106620cec59289c114be1f9c2d58b270262273c57088490112080c37c86c1021e279c0c081a5014902264e08b3104d610ac3038c9102fe17ac4ab8555079e02241c788970899058e1d883af14960da4290806e814b02940c6414982922c9a05eca8b07da) (q (ReplayFast.packedGroup 6 0x2c946b5887f0b0e30ac0fc86ab00a200bc5958b2f164a009c73c83351b520a8c168801b066235541b9892d0dbe36c443f8d6b0b0e07e435581310a423dd459383a104ba146c7418ae50d7605bc20e840d011101467478b37142200c673c8e8f166e14845938dbf038e14045f18de9161e02647cc8e8300be1034309841d02a9006e01384c71dc23b34595859700363a3c73c8ccd066a36a415182d1123e33840488291125a1b7c37284ab0dd636c401785211eea3c2c0018b271b7e1ba40e385011b8e081c6f48b0f109a017c2548f990259006e5988ccd066a36a41518e7900ba009c0178b2b165e061c6f48449123e33842638ecd0a423dd47858ee105a200c42848f991aaa0e3409981a905ea305474180870d561aec0b781cd109a034c00d4031804e131c7708ecd066a36a41518e7900ba00bc5958b2f030e37a422482d1164a0cdc4968c150d5612ac3758db11ad614847ba8f0b164e36fc28083771b8e2c3c04c8e83010e2b9442684a91f3204b2017cb2f1656165c66683351b520a8c73c80bd1bd211240178e8f0dca0b44048802716620cdc4968c15166e28446d88f0b164e36fc2808dc7161e3a0c02f840d083a292c1b48521006235ac55785091aaa015c0a082dd036900c605e8027166200bc04885211cf23a3c6f483351b520b4419b892d182a2cdc6d88dbf1b8e2c9c2808b0f1d06017c20e8b2b0b2e0a8c22486e5142210347858a4b06d20ddc04c8613036a015a017cf0b0626009c05e8b31005e2c9428480951ec237a466683351b520b444968c1519c2247c2a28d69054209dc73c82a308921aac74186bb02de103437a84d516ee121c6aa8f9916560bec2128ee1164e36fc069850106022b9419d84c701e629e44268405059e0dc452581b500620882017cccd066a36a41518e79017a37a422482d10006009c02e8b31066e24b460a86ab1b621cbc2908b7d0c420c4c26a8425165601d47858ee1164e36fc0e581c90a02371c5878e830d7605bc206802f0a12355419086a110fe04c40a08f6104ce146c5a286f500a22b9427c841d11a6292c02b84a9106a01bc2f888ad181500be0138003164e07240e5854906260bec212833b0d8e29e4202823106d600ba05ec003038e2c9a037c835158a2f7a02ec0031652071c59340319dc20b32013c06f004e000c0e783a4804f2cac018881700622cc4595806f0c42009c0188b31165601bc0018b270392072c597871b00ba2cac5988ae1139e200c3108b2f00ea0c442e089c114e221245be828b05e210d451a8a75090e025c36a8051018501764e0861f088e181c1a940319656017459385011b7e02f46f48da919c2247c73c8b25066a35ac14b8db11b8e2c3c74182a10eaa026457283cd0c260b440678c150d760c0415184490d5605bc00181cf14a60ec41d78f0b14960da47cc8ecd076e00c429080571ee901765978b2b00062c9c0e481cb1cf202f46f485011b7e36a459283351ad60a5c6d88dc7161e3a0c16880cf182a1aec150875501320c04572806f05461124355816f1e163e6402e8b250262000c0e780ed14a63b32076c003164e07240e5830f164a137c258831714ea01440cb81831e162b9c7b08ccd066a36a41518e79017a37a422482d1019e305435585011b7e35ac14b8db11b8e2c3c74186bb02de338448f82a10eaa02641808b2b075e1bd47cc8ae51daa0ec452581a51afe0b3c0af405d9eea14840588ecd075e3b541d882ed00ba3d840a689d68187212431089c110160e5418482db12ca109419d831f09f102f600181c7164d02de59881570bcd01de263836680df000c59481c7164d01767ba85210111000e0018b2e80633b3403b401b95ca042a001c0311656006c02e8b310006044c19640699dae3b84043884d0185000e595801b00620174593880302da18bc5988af70882054c3ce80031656006c0188b3115ee0d2a001c13d0f2a09ac1d3800314e231da001c33b01ce00a4001830d04fe1024154838103e62ad40d7405d964a03b4598801b00622cac0e2800910fe165c7478e79066a35ac14b86a3037e36a449686df0dca36c43748b37142236fc6e38b270a021484770862f15ee0a844dd805d0eaa3b345d08f99098e081c02f840d109a3b5477482c706d201bc2638b25026221fc59380091b523b8402b82050d5a184c28d8de900d202f41438a9680df3dd403782050d5a184c28d80b71bd103b6592801b00622cc418980ed0eee002424e835481db2cc4595801b00622bdc4e782d3199a0cd45928d6b052e1a8c6d4892d1b621ba459385011b7e371c48f82a119c21d545d08e79037e1b7c3558e830d7605bc2068ee110fe1484317805d1d9a3e6404684c7010e3dd4426839f1bd20d7c1b08d5515ca0b3c76a80c398c61ab4357836902c9029644987930875027609884c100122c5400388490fb601ea005cb3108be0e5c005409589aa10e45bb40899f323c2c573832680eb2afc52d81c280d32c9401b8b2509ae04c447c8ab115f2067c2e1807480af07ec7cc837d033a3d847b48242808f2c945388de90fc6030c6bf887d10ae08f44748729125500c619d801b00621f8c310806900122c9440180950b8202246aa8373042e2cc45958f990b7e35a419a87231dc23c2c374809d012a01a400d803100122c942e08621165616fc3f18b31008e273c22c8a7106b2) (ReplayFast.packedGroup 6 0x28341b3808783be14840fd808681132ca43bb8b12810f017c034825e81072d74034407b80da13cc37886a880ef1abc1d8807680a321341d885af00a101d65938103028605840e7817a80a73a3c0298057191e220a038c2b304a501be264851c808f15e45e182ea806b00d4647804680a33b345ec4013898e0142006c00d002501ae07d865d047d01a67c78cae80bf3e640ce405d8956073202bca110dd5014e36986ea80a31b4c376404f87061b82023c3831dad00d66068ed680671354100402586c62cc200dc35b04a1002e60a80d504a100266be8d7f036e1592003c259198d000e004800b1656205c00d8b251656000c0048b27000e2cc45978669098204c40fe80250636153a012c7db03ce12ba003cb2b0016001c40b8008800f2cc45978b25000e2cac005802500362c9c00181cb03921c6c04e4007804a006c5928035000e04c44e78b270006072c0e4871b00160024424801b004a1f8c5958621024a01c403d80bf006500d65928131139e0df426b8b2700120094005801b00062cac0e581c90e3618841bd8119006a0c22019c01b158e00240128b2b0c42117c21786c316f21d6443a83dc80631c6c25d40099662006c0128009164a00cc40e8b2b0016165c7478335022a1a8c0df8e791bd211243728f0b098e00c408d8117098a19a45388b2710ae35a477087e30006073c40185090b8207942ab8f991aaa0c142c38ecd0ab612ac0d486eb182a081c0138047039e1f8c4748703165e130431f81470636153a023cf75025a12a44e7804700bd00ce59381c7000500c6595801b004a00245988031165e2c9c02784c100660144434886317ee18840294051804a18840284053804a006c3f18b250006073c2eb8aed15e6002c5388b2b165e16fc474861f0b82134c3da85f30cd6154434a8693107e141445f8a331526023a028c031003600940048b25001629c400d80250fc6000c0e78b2b047a23a40928b05170e21143488b010f2900ce00d802500122c9459784c10006073c21c803310d21e443264033804a1884019404f9662006c0128009164a00c440e84c700162cac2cb8e8f066a045435181bf1cf237a422486e51e1635a47708003039e3d8429089cf1f32013c0288b27004a188401940519eea0b8c60a8b3714221bac1f48237008e009c2c3811d040d013e00d802500122c9422c89cf165601d43f18003039e218c21786210c4e17cc57988770cd614ac2c4887b10f2198a019c549003600940048b25001629c43f18b2b047a200c2e08125170e05c4348809709ed00c600181c7164d00be1038026804b2ca400181c7164d002e012803100362cac0178c4d0006073c0054031805e188401780330062009400d80090006073c3f18b2b164a1ff42ff8b89165e1304474814f03d500c6012801b16622b2c027802f00122c945958c4d1346000c0e78031106a02b431285d5139e1164633892709fe222a027c02f003600245928033103a2cc2019c02f000609bc018801b004a00bc00181cf15aa2cc457b838880630994597402f80062ca40e38b26804b2cbc01240279dc2131c42640258006073c0128027074a2cc457b801b16560024592845908d205b4201402780062ca40e38b26804b009c592802f004a00cc2638ee11662000c018801b199a0cd408a86a3037e39e46f484490a423dd46b48ecd039e338429c891f0a1219340d486e91aaa1c0c5938dbf0d5603e401184ab0dd6020a019cb3100361884595831305ce241c027403184de0992012c425166213540178b2b00360c4c001862104ca1b74019809516ee29d4012823d11522d14621402f80062ca40e38b26804f006c0018b27038e2ca459581311662137c189862105620dec334899307b9006e5988003005e009c00d8003039e2bdc34c402f9652071c5934027804e006c0188003039e2bdc3178b2b10ca265c40181a70b8226ec196834b16e206c44868314804f131c7668b2b005e0cd46d482d1012235ac14b892d1b62006c0188af70c5e265c67082a1123e069c1a5890d10fe07e461582071f32009c770884d012221fc59585971d1e39e466683351b520a8c1688d6b125a1b7c37284ab0dd6000c5938dbf038e14042858de9161e3554613805f06ba3b5c6318ee906d20824122403180062ca40e38b26805f00bc00d8031000601441128b2a80a3071c593403180062ca40e38b26805f006c01788f50006073c0188af70e8900c60018b29038e2c9a017cb2f1656006c4cb803115ee0d2c0d3890d004e131c7708ecd1cf2333419a8da905460b445928d6b052e24b436f8db105422cac00d887f03f21aac25586eb0c46247c6708003164e36fc28083a10a16023401783e3013214846aa8f751d062b947cc8c2700d100c60018b29038e2c9a017cd6b164a0dda00dcb3100360cc4028809110fe2cac2cb8e79199a0cd46d482a305a235541b9892d0dbe3a3c372802f1b623dd47858027000636fc3748dc7166e28440a0803080a3009c5958003039e017400d805100ae2cbc18984250b7e273c562861f01660cec029840480af39e466683351b520a8c168801b066235541b9892d0dbe36c437486ab00062c9c0e38de91b7e371c2808b0f1d061aec0b7802f165e3dd4013814100d501460178e79066a36a415182d100360cc46aa8373125a1b7c6d88b2b0b2e3dd478580270006))) (q (q (ReplayFast.packedGroup 6 0x18f2025c0310316260c4c3897d00122c94001880300aa2cc4486804b0f2a06ec538818480ab000c0048b250062062c59888031306261c4be890d0efe110434e85bb0cae1a1201dc3ef049e30ec1dd4031801204e4592402981fa1d32004cb310676000c042840f00760024293808a8013000c004803f0342015419d8af7164e00ec14a808501ce00dc014805900ea00c42678073119100c609884b0801300ec02a833b164e00540048003052a02144e780e7081e015c2a080d107560e4c41b808d0efe1e0432780310006103c00a8085052a15041d58393106e0e2c2aa802900f203c458d82671582028c39f403196b200c4055815a806300dc0018015052a04c410f8b2b049610f4018408d80760cec001840f002a01545938085052a015c2a083ab07260e2c0048079139e039c01b802915ee042c0778119050a0b540548267083e03c419f8bb681170f2c1c7407583420a5425e853500e71cf455a888680b3103c07080e5083e0f1c06e82b5168e035c21b8837013e1f742b682ad16461914595405780aa0cec57b8b27002a002400189bb00760a540428a9b139e039c207803700521c7409881cf0a9e2cac4328057164e00545c081cf0c720a540428af702621c941e583c7075603dc08182150aaa1d040258059099e232439e82c300ea025c04d4059820603dc1e383cb02621bdc42380e303ba00c202bc393071e2a9c04588370146027c293874101de2d1c1de804b083e08c411a81a305fa2e0c5058a0080972bdc40183a3162d00ee24f8b2a80430a54098854313f100260018639063604bc4dd85c3007a0a7457b8015052a04c401d80f7000602e4025833b00122cac0f781ed093e04a2004cb27006e0054001871d01ee0c6c4dd80b9009600f414e8af706760a5409889cf10760084595808510ca103c0738271075600240d18b0b06be0d0c323883718ad00ee593871d1656103c54f803b06be182c2aa89610d1205d43bf817b012e05e40b0403b817200f414a8085192900865938af7002a0a1401d8119004215540bd84730bc501564248b31074a2404075877f0f0225e45954049824a2cc2018c1a30221007e59585971d1e39e47708b3700ae131a002cb2f0676007c293813b006235fc6be81bd164e000c00280bb00aa0aa4296840b050500c60e38b26803f2cbc593800501ce04ec001840f0202021405d8d7f1afa06f41448045038e1d3c54f82a904e22d940ac8283044e035c2d880c7006100160028b2f022d00160018b2f01760ae408e8b2510ae007c09d8b31000a04ac07d8a8d0efe1e04595842f01210016598800500922b1467240499662001447a8357164e01e4026871b1155007e002801f0a6200141898ca31661007e5988ae1164e30ec00f816901e900160018005038e2c9a002cb3106760214022811d164a0a1c0028b2f009215542078aa700120162024cb310c66240412d88aa80132a9c0578248800b2cbc19d8085008a0a1c14d8009036e35fc6be81bd0266149c024800511b2151c5934005809230ec0998555023a2c942e7813b02d2007c1d58b31008a21844e7833b010a0a1c1c88837011a001451d8b350f1e06cc4fd8493090e123456080ff0c1e25a403980a1096d023608e8b2510ae21f414982af0259002605d840f1026102c0688008809304cc2938555023a2c9414d813b02d2007c1d58b31008a21844e7833b010a0a1c0db8d7f1afa06f442b808d02d2007c1d5833b02260474592813b02662cac293829b067606dc6bf8d7d037a215c024811b013a2a32089c40f0725023654380ff026a149c08e8b250536011404282871afe35f40de8857082a2cac5938113043a023404e4135872220dc4fd8a3b17aa02a4595811b013a2a32099c169003e0eac19d8085081e0e3a024c0a9009206ca096c13b151a18846bf8d7d0ab2200c04c4009884e002202cc05903650346293821b01a20e3a08ec11d165d04ae0e38b268253103c3b9408b9662042c045838e824b2404319411d80061c74593411b8846112a08ccc3b004101ce29b827d00e5045e598800315ee2ca409d828d164d044e59489db038e087417041118a6a2d3a07dc2ab1006064a021cb31008618ca076c0451b522c9c670865d05a2033c2808dbf0512327c40d80bb0f0603ea026cb2701760ae40a8874f05561c7459281d1151a103c156804d0c6218d442281bb16320f6a026cb2514e2170405d82b902a20744546840f03760cec02687c90221013602680d3165501365928b3103a203b460e87c30f2a01340218ce4822326240c2400b925a002a00ac0150005042e4e78bc0817f28e405f410786762242033c2d900cd040602281d10b5101ce0e9807280970c6c0a6804a81f313046404015808a0054594404f818a39e402740f3964a1c0452440719cf201c2076cb251006061206ac5c105722c7446040d390d221941ff40918b8229c46358c1d0f31011602280908187283c500409183762cba022c0c3164e02ec0488b25008a271c40185c114e2187c595841b108a20fc31a817d0f921e54026846881872c9c49b80bb0512104203bcecd17b201da05fc69b054902f630381e8815b1484034407b989201ea04eca7118ed02664dd8c5a812b3b842638bce81232cbc38e8b26811f00a4593408d850e04ec39382e080a73a3c62f805280bb0174774884d0dea) (ReplayFast.packedGroup 6 0xcec525801500f607dc04a88ab008a00b2002c0bd164e000c056865d05a2048c4968c15193e37a4002871d07e201b202ec04f102e2caa023c03914e20174018804710062cac04d80390006013c20780bb0f96034c06a405d80062c9c01c880300621c7404d4031801a013c01c80ad0de635544a882d1008200a43e48de91d9a3384046805d00722704018405d81a20172020c039164e000c03c88030b822cac02a8a7119860a5403b80c501820d5c03e8041011e024436b806f015205d2048c03900ee2cac062807d01323172047c0090006013c01c8a711006170409b813108a6187c05781e1138e10bc0484077817a02b40388039001a013c0588b2b0b2e36fc0e08e79066a0b4406786df0dca330c061801f166e33846aa812300e620d45318055029e1bfc38087c9011e37a444580d11106075401380290106000c593801500ee07dc24240c1964e02f401c80ad00e200240018083009e02c459585971b7e070473c833505a2033c36f86e51986030c00f8b3719c235540918295013201cc53880791006170441a8a6300aa03141ab807d018200e45938003018a01f440185c116561f2c38e859b015d03066f480d11106075401380c7055a1b5c1d6845300de02a409880c1138e05cc00a841b1582284c50040c7807210bc34e40c58012000c06280bb007e0ffc20740c5817a013c05680710106000c593803900aa222c0588b2b0b2e36fc0e08e79066a0b4406786df0dca330c061801f166e33846aa812300e629c441a8a631bd2034444181d5004e03140068028818b005403b81f7144a121409880cc8187000c60a8de9027603b2060cb27000601e41fa81fd02621c6c66c84ad031e04ba01ccb2f00122c9c0018b29038e02ec5468011007102f62808b26815b36a4006c04f001901c6747804f8012000c59781068027020c02780c500260054038802680cf019c0014071876202c47668070814b01d466a4029800600a4593408d80d6048c6b586f31aa901760068da9001624b460a8083098e3b847b083a9005a0172041cf0b001101de061801480433b345ec80770105007601683b08033000c00c801d004101a6016809480bf0024785802d0762292c5ae81f100be16cc03440118006004400b831906f1022600187dd1832073c56d400980122cba018c031166101860308b30807b00f400140519d1e2cac73c859711060142010c71f0041020e248807b83be07c4056805e809335ac0358d5500910196670851b18921f9c6aa4049964a35ac43f807a808b37a4068403594c60122019c613006a025200acf6114960d3c7ba8f610a42020a006c015164a29c45978045165208b400a8b250006035c05e814f011a200c19d8621001a022402c8b2b0066047c465883101aa095c1df80f1130229842f84033802a2c940228b290006200c2e080650fc608b401986530aa21b2c0f287968067005459280451652000c40185c10676003c207862112da13dc4e382b9077e101405280030192032c0228b29045a005459280bd029e02340328b2b0b7e030430180f10f2a30d44c08175105603e4530875b00662802060cb25174e2fd2052c5c7021e005c0228b29045a005459280bd029e02340018b2701e226042a784a30c1d003606b800310d2003400a8b25008a2ca43f18b2f045a170440180bd0c420cec0078595138e1e8c0d880a50006035c19d8595138e2cbc59580c71656298406040c781be106c41f80c6814b13042e680a481130054592808880a3075402840d780122cba031cecd098e018a068cb271b7e143a05bc81b016d019e1a28066816f2c3c5d08de9000a2f8a041c7050106017e05b805e808f011c59240c796560f9c59840c19656310c5984089808a0224598405180a2009a05ec0450c9902de0ca8328808b0114001403380662cc2003c007166102960528b30816702cc59840af86922cc2055c259166102a60748b3081431a1c598409d8a962cc204dc6d1166102661ac8b30812f2a9c598408f924e2cc2046c5091661022e21d8b3080fb23f459840758f022cc2039c9cf166101965638b3080b32bb4598405795e62cc202acbe9166101363bf8b3080970cd439180cf022a0b4400a8da880932cc43c088fd19c9010e3868746807f2c9c03c804d0e3500ee31d80c1165100ce5be8bb51815003e0078011063616d2018c5c1157a0964595402388822cc2004c00900063184593400996562cc44e7804b16622bdc5938009164a18e40018075017601541fb8b5f01720a5402b8031012e023c04284690116073c0c480430062000c04b804b00ae01d40048b250c722cc457b808b0312073c23480e7017601541fb8b5f09b6133426a80230c0a19dc57080bd00661e5411182c080472cc40428b2700e60a54011803b050a00fc61d8059097e092c15e8aa6807f00fc36389ab063a0c8c4bb80650579010e5bb807d07ee2d7c5988049008633a4124407d811a01f4363884b12f21c042dd899c811b155412480a30f49022e5988af708d22c9c05b83a50e8230ec54f878501e21f7203ac057084a000c047820a80e70a5407b8b3f0e822a7a02ccc3b035a073c1dd405780122c944dd88030c720264598805701e60164082860b165501660048b25100618e404c805700b2015c0048b250b82200c2cf81e280b32c845954057801229c459240558efe)) (q (ReplayFast.packedGroup 6 0x36fc0e0871d1bd2012c60a801b000e005c04c800900460a7453a800b1aaa007c00a83730019002e00080390132002421e8022801302b405e8b270006013c0418001007202c403c8dbf03821c746f4804b182a006c003801700163554004803d003e29d400a83730019002605e807100062c9c0008083009e02b401c887f1aaa165c0588dbf03821c746f4804b182a006c00b8f61001201040308d6b05ae003c62f8e79003e220c37a81d5004e292c043806500650026593804f017a000400180ad007201c443f8d55013236fc0e0871d1bd2012c60a801b000e005c01a80090076104c67080811ad601246248c5f0a36004a006c071015a013c73c8b371dc2034402840098012000c000874506ae001c00684a3104d003605e80390002000c0088b27010601c4056804f000e27542f480b102620a546aa8ee11b7e070438e8de90096305400d801700320b142a18a9507b2283c670812301a2317c029801500a1001e5958b270006093409880790e362e0c0088b27001a002400080030042133c005801d00e6093403c871b006e0d5c0988835163612bc2ca84c3083e2ad448a8a9f199e2c1c2c08527000d00860018b27049a01e438d8b76803b00e40088083164e00040278071015a000c005824d026235542cb8e790e3a37a419a82d1037e11243728017016201cc77084bf009601e460a871b166e007c00e8015004a28fc51e80a70a3e21340ea802111050096000800300222c9c00b813100e6093403c871b106a2e0c50040218242034200ec001002201cc41a801709ae283c2598a00802f0034014401194c60002007c0ad017a02dc6708c48800f2c9c001819f0e3e068c04983d301b2001a005ccc30001001e03f8002800300040068028800302b40278ce10cba0b44067800b1bd230547668207002e2c946b5806b01a200b41d8804f015a02f4004800301062c9c5978079000200446548dbf0382338432e82d1019e002c6f48c1500363b341038063081e0ffc38d833b001e153c1978043002a001c1d983b5154207fc02d4017815a00240278003164e2cbc03c8001081e0ffc38d8b2b19c2197416880cf001637a460a833b08021704278804280170024001833b165e00fc45540078012000c0008085081e0cec06d832e8003000c5938b2f000e005c0058001164a043420980b9016a2e943b8871b0d41000601c8b27000627042e08abd00022e943ee400b809e02b401c8003001a3b3405d8de919c219741688007011a002c2638ee1198a24b460a802901a2011a00bc003001a020c056804f002e02ec6f48ce10cba0b444968c151d9a081c013800b098e3b8466280290029005e0018071015a00e4041804f00422cac05d8de919c219741688007125a30540058ecd070a205c592801700e602ac01287790092049c031801d0029008604180ad00e2013c0018039165e02ec6f48ce1000e023401880211d9a1974168892d182a049c59280170016018c00a802d0761008605680d0800f02b4038804f000600e4670865d05a202ec6f48ecd000e200c5928d6b019e01ac60a800b01a2049c0318017008a2c9c01c800710062c941558b2f021a135c010802b0261008601c8003164e00bc003880300420d14597831908262c9426b810d002e0214207804d164e000c01c8021068a2cbc18c841305de14cc0038803164a04341558240809b0e4c04b8837013e15240398495147e2f7a022c0710106013c7668127002a00b41d8402f80e2013c05680390006001c4018b25002e02ec6f48ce10cba0b446b5806b00163b340678c1501a2049c03180468043000c5938b2f000e1f745d280ad00e2020c01c8003009e200c5928017017637a4670865d05a235ac035800b1d9a033c60a80d1024e018c00a802d0761005e0018b27017202d40108b2e800f2c9c0388083000602b402780bb1bd2338432e82d1165e001c0028d6b00d624b460a800b164a02e405a8ecd002e1f742a78cb91ec2034409380630dea03c40848f7500bd00860338cb8802f00e45978007000a2c9402a805700b2005c0278003015a019c05d8de919c219741688b2f000e00144968c1500163b3477084c7198a011c04d8048802f00240018067068a2cbc18c801700760214207816b0726025c1c28073165620dc05185eb18ce1cfc4a68933158213dc0ae8a010b3a02fa003c04f000602b401d80bb0116338432e82d1037e37a47668021019e305400d80450fba00040038ee1098e331402380d1024601ac6aa8d6b005e2caa023c0710106013c7b086f51d9a049c0138a4b00d201ea022c003015a338432e82d1019e02ec6f48c150042001c021c0ad164e020c0278ecd0cba0b440df80cf0036131c7708cc5165e081c013801517490086001800d0072028404280670111001e01c80031832001c001803b0176022c01c80030076270432c85d0800f00346b58b25005221fc7b08003007201c4041804f015a2c9c670865d05a206fc06780bb1bd2305400d8ecd00d6034409380630dea36fc0268075165639e42cb8007110635541308020805f00e440185c1014a10f4135803914e21bcc36b8043013900160278ce1008e355400280411d9a01740178071001a2c9c04180090006013c0568041008e00a47b08ecd00ba3b84595859719c2197416881bf1aaa048c4968e790dbe1b942638cc50dea) (ReplayFast.packedGroup 1 0x165e000c5958b25000a001c01c80350001001e01c80b30001000e59580ad017a2c9c00180010072013c04180b100f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000400000a00000000404000008a010000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000400000a00000000404000008a010000020200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000400000a00000000404000008a010000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 76, 85, 87, 91, 114, 122, 157, 159, 182, 207, 229, 231, 234] 0x4a00000800000400000a00000000404000008a010000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1706d929e)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x107131) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x104a07) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722d452835)) (.fork (leaf 0xc21742d84d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0x13623c45883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722d454839)) (.fork (leaf 0x1021842e859) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5588b) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1538f6)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x20220430841) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10815d) (leaf 0x11b806))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e234466851)) (.fork (leaf 0x1e61d439863) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22e454889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e62d459893)) (.fork (leaf 0x102159) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc598a7)) (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c16f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2b9)) (leaf 0x1e22c456831)) (.fork (leaf 0xf21642b819) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x19a2444688b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1558fa)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15224444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822e45b8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15e23c4580f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17a2744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1736df2a0)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x18ff1862e)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3a472865)) (.fork (leaf 0x1962ac45883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3544a855)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11620c05803)) (.fork (leaf 0x1622b4558a5) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1548f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x120890))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1528f4)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xee1642b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1722a452889) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15687c)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1101df)) (.fork (leaf 0x1922a444809) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6a054)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16a2cc52835)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346584d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1508f0)) (leaf 0x17e2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43685d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19a3144684d)) (.fork (leaf 0xde19c2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842c851) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13225c4a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e6f52a6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746689d)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124898))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2984b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2b45282d) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xb215c29847) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043f879) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742a81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a626c49883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15222414809)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61b435863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14227c4e899) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c69853)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x5b036)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d459835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17a2844e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x151872)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x2b5)) (leaf 0x1e22c456891)) (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227448821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f62f45d83b)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x181efc2a8)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae15c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e635469893)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e62dc59833)) (.fork (leaf 0xbe16c2581b) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3a473867)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17aeee2a4)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19426845))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c234466851)) (.fork (leaf 0xee1d439863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722c454889) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1887092ac)) (leaf 0x1822c457891)) (.fork (leaf 0xc21642b855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623445883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x10aa13) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba35469855)) (.fork (leaf 0xf21d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xda1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744a88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x150870)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1d42e855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43a85d) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432825) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2d452835)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1578fe)) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1021842e851) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e27c4b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17def42a6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10915d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744680d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1541a815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1de2bc5582f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744688b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1322240c809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822e45b899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5702e)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d4598a5)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15e27c4780f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1822f45689d)) (.fork (leaf 0xea19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x173ee02a0)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc59837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ce31c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2b3)) (leaf 0x1822c456831)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b22644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x102175) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45582d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2444780f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x107163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a6ed2a4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee1642b817) (leaf 0xba15426845))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043e879) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1568fc)) (leaf 0x1622bc54831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023846f8dd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6d05a)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5582f) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x172ede2a0)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1aa15422815) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43683d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2d452835)) (.fork (leaf 0xfa1742d855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18c7112ae)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1aa3144a855)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec5588b) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x154878)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1ae15c29817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc568ab) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x15e29c4782f)) (.fork (leaf 0xee1642b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c436851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x16e2d459893)) (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x19222424809)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x185703604)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x19226444809) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6704e)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16a2cc52895)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c63867)) (.fork (leaf 0x14224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xca18c22825) (leaf 0x121892))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc53837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x2b7)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45582d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15587a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13224444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa324628c3)) (.fork (leaf 0xde1b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xf21d439835) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e23c4580f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea1b432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c69857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x153876)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438861) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10615d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e62d4598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822c457831)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023846f8d1)) (.fork (leaf 0x15623445883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842f85d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x16224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x10e1bd)) (.fork (leaf 0x1ca1b434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1c23646b8d5)) (.fork (leaf 0x102a03) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc5388f) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eda12ecdf91c1d096e722827d1c8d096639c873b044109564ea8bb884a71ebc128c7650eb509264ca8248822b400c08a9004849f3d742228f5e84931cec5224243968a31d45a442419e5e3d12119cf9902263e6a113d023044d08be5dd83d908e108b61e18bb884572edc2bf839e83eb26d40fa42298d3604120ffc1ff2059089e0ff902a841b08345dc422595362a645e3422389722eda110cb7116d62f1a10fc8e70dbe1c2a10dc7b5172e2b7210cc76b0209085e5db857f07410856518820f88e62eea106c40d183e103a105cbb30afe072a100c2090b5107fe8138117205107f6438886f020107de4d981f683f71ca462b872a83f3239c36f870883ef26c408041d383a62eca0fac471177507ce3848c570e0d07c649f8b5914b507be1d18bb683db045c2fe41e9976604ec2bc815a83cb2ed4097827083ab042c3b187b10eb50736221843f0205072e0e68bb2838f28045028104838b24f454e8a5c83870f3c1e580fe83830ea41d78102837f412482c416382c63a9a0dec1631d4906ee0b18ea28373058c750412b825636ea0dbc12b1b7106d60958db6836704ac6da41b1825636ca0a0c1411b5906be0a08daa835b05046d441ab8282369a0d4c1411b4905160a28d8e834f05146c641a1828a362a0cfc1451b1106760a28d868323002c6bf418f829e34b20c4c14f1a55060e0a78d288303053c693417f8176342a0a4c14919f505f60a48cf88297052c6764151829633aa09fccdd02a204fc667417b82a2332a030cbad00c105e61ed80fe82eb2edc2bb833b073505c639f8741178d05ae49d8a9d14bd05a675c8ebb02cb0cf45db41639d36000474e415b83922eca0a6cbb300ba2eda0a3cd031a0a02663578099177102be0578bb4828b360c0858d84828336846d1813d976604f45da41339b222ff46c9412d9b7a36fc0ba8bb2825736bc0878db081fb35c46b78bf51a8d02f607e8d5a8017002c6b58d5b0252002c0a1814f1ad602f468e8d2d1a7e002c0a780bb1ad602f46b68d531aaa351c69d8d2b02b6346a094cd3117e634ca05ecd5b1a262f9c68a400b82c602f40a78d2f028634840a68d1102923404096812b026605040a281290016415c82a8c908017002c64f4129825232b20a2c145196d05060a08cc4826704cc66a412b82563392096c14719e502f60a78143017605240a58d431a8a34cc6968d1d1a3e34546868cfb19da059409f812d199a333c6648cbd017a32ea0b2ccdd0e3e33620b1c14f028602ec6ab8d591a8e054c69f8d2d1a3e056e6858d0317c234120a9cd471a622fb4699415182a232e40838cba82a304b465e414f9a46043469241438176053468740bb829e05440a1813f025a337c6708cd9199a333c6648cbd017632ea0a8c14b19dd053e0a48cfc829b05340a5814719e105360a48cfe8297339c0018ce8829333d40848cf6828f04ac0a18ce2825704cc0958cd2826705040998cc2828305140a08cb4828b05140a3905520a6323a0a3c00b193905160948caa828704ac09f8cd0825704cc0958cc0826705040998cb2828305040a1905320a232320a1c00b193505060948ca8827f04ac0968cbe825704cc0958cb0826704cc09f9051209e322a09fc00b193104ce0948ca6825b04ac657812d026641348258c868267002c64a412d8252328a095c12b025a413c8268c88825b002c64b412b994a04a65d68ca080172ea464940098012310c0054123801231040054117801230fc0054115801230f40054113801230dc0054007801230640054005800a2f5c003410f800a2f54003410d800a2f4c0034003800a2f44003400180022f3c001410b80022f34001410980022f2c001410780022f240014105975e2eac5e14103975a2ea45e0410197562ebc5df40ff97522eb45de40fb92c2001a07cc95d000d03de4ac800681eb249c00140f3924a000a078c79b000d03be3ca800681db1e3c00340eb8e9e000a071c6d7000d038636a800681bf1b3400340d98d8e001a06ac6c5000d03463498002819f1a3c00140cd8d16000a064c685000d031e3408006818b19f400340c38cee001a060c675000d02fe31f8002817b18f400140bb8c76000a05cc0070c72001205bc0070c6e001205ac0070c6a0012059c0070c660012058c0070c620012054c0070c5e0012053c0030c5a0002051c0030c560002050c0030c52000204fc0030c4e000204ec0030c4a000204dc0030c46000204bc6050011024e3018008812317ec004408b8b2e0022044c4c500110216260800881070d3400240818696001203fc349000901f61a3800480f70d1400240798686001203bc341000901d619f800480e70c1c0004071860a0002037c2ff000101b617c800080d705440024069829e0012032c14d000901660a5800480ab05240024053828e0012028c10f0001013e0858000809b041c000404b81920012024c0c70009011606280048083030c002403d8182001201dc0bf000900e605e8004806f02ec0024035816e0012018c077000900be03a8004805b01cc002402b80e20012014c06d0009009e0358004804b01a40024023805e0002010c02d0001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e00080130005003600080110005) (ReplayFast.packedGroup 6 0xdd67be81b886e73d6c7b743719eb23db21b7cf2f1e8d0db67988f4486d33c1c78e435d9e123c721accf091e3d0d5e0b48ef282c739b40b143519c8639621a7ce171c55002e0058e06869b002c702434b9abe067209fc34b027e34e21a5cd351a99063e818818e836f40bc0c741afa06240d20d3d02f2069034e0698dee82f7034c6f6400b81a6002c6f8414982f63752069c34b034e06dc0d780d3029236721a5c17b1bb10d260bd8dd6831f40cc0c741ffa04a07fa16cd01505b10bd680982d885cf404417a42e5a01e0bd208acfed02290b8e7f58114837b3fa40de42dd9fce06f20ddcfe3037506e67c581b8836b3e240da42339f0e08cc16e8f92846708cc7cf41699d6e05a20d9ceb5036506b675981ac83573abc0d541639cfa058a0cfce7b033d060673c818082fb39d40be42e19c920b7e71982db9c3a0b5670682cd9bee06c66f181a9825a373a0cecd7502a104b6163812d036206a46ca8d73033904b60968dc0858f3574150cd351a91051e6648146837f331c0a3418f837e063c16a903e831f063c82341bf837e0a8416a903c8543063c8224115822a400416d8ff6822b045480541bd837a3ffc16d8ff4837b045480441bb83763ff416d8ff28377045480341b983720b747cb41b984663e8a0dac1b505ba3e520dac2331f4105a60da81b902d23b120dcc2e11da506d616f8ee0836706cc0da81691d8506d61708ed083670b7c76f41ad835a06cc0b48ec083670b8476741ad85be3b720d5c1ab035a05a475f41ad85c23b320d5c2df1db5058e0b181ab05ce3a2a0d5c2e31d31067e0de819f05ce3a220cfc2e31d2d06060dd818105ce3a1a0c0c2e31d2905f60dc817d05ce3a120bec2e31d2505ee0bd81b501a636640d6417b825a37120a8c151036606ac0cf8d9682a304b46e1414783020b340a3817d02a205ec172429b8ece217c183428985122ed2088c10b02de04d4088412382462e2c5cf410982120b1a14ac277023e0a8414d425182160942043c1090156021a145c10905290a165da812f05150a0e54c8a9b050a0a0a1a3c435184a10da004c57b001212bc30843458e16313c3884197832a2fe40cb40cb821a032a003c00712390d0e2048bb8868300044954117822e2e2219fc1230c150cf623d8bba8673043436c4327939e2ee2185c00106150c9600186888647042c088432188162ee218ec40d17710c4e2088bb8861b044c2634309881e2ee2019c107006505560878154860f042c3ad426b84d62ed2136c26d17690bde00382f684df09bc5da430582462e7a179c3a5176d06861cd8bb6830700245d3414b82121a62094c0090c21034e0d080d31af235bc39e8d7081a70bcc0c18d5b0252060c6ad82f301a6052c6a68d3503020b340a3817d02a20b940bd8cc717b23322094cd471a9604a40a540d39a62034c69942d384060b4c159430386c20da407f430191c61ab438642ff976605bc09a815a843f197c10f42fd976604bc0eb81d285f7135407f42f995ba31fc56b42e585ca336a0c1c1831ac50b6616c901c85eb0b6480d42f3830635920a3c1471a0d0b361668d1685e32c0c56e42ef84762ffc11f42ed9ff22c347fd42eb9e160ec478642e99eba281c7af42e79d02051473f42d79caa38e471841d1977611c45f5847a832307445d9418996ae2d445e3417f977611fc253847a82a715fc0ae8544829f1ec43db8100828b0b5c5da414388b6281c5dc414187422eda099c7c50f8e0402095c1070c9502f6220843d178902ee78583c11e19002e09982e7025605040a48d9f028a06240bf800b0176050c0a78d7f1ade36046988153017a34cc6b886ed1a0902f66858d1f017a34cc6b887151a2902f66968d1b1a5635046a980bd1acd05fe0bf8d3b032203f46a74189832203f40c48d531ad2002c6c042e7825a3722099cddd1bb60b9c0998dcc85cf05246cd81af036e069e0968dc68293069c17381831ad205240c48d5485cf35f40c18d631ab635ec6b88bf71add060e0a48d511a9e054c0a5c13f1a6d052609f817f1a7904fe0c182e705d205240a582e5027d0ba60a38d0885cf0b3468c42e5976e2ecc66c805f19ad0b8e74680071d1d0b8676380051d910b7e5db8ed517760d9c76b42dd9f1a088c7c742db9fde2bd47f842d9a0322d7480b42d5a072048c81d418fa0820024821418982fe35040c782cd028634720bfc18905aa051c0bf42d5859a346a134c26917690b3e09881d703a10b3668980af1a290b2e6b78d710e9a1d1c0824261891e1214130870c858f26b43518698858b1b6c36e81008587297c63d8a608583272c5dc42bf976a0a2415ec0a502050ade5a08c83168d05e61eb817884e309c45da42b596e62d02158c42f00f210d2156c72d01b20aae39b81048553081410380fe854f2d645a442a197c608f214ec11f03ae066214dc277023e08fa14cc5bf04f608ea14ac207010d0a4e27384e501fd0a465db822307490a3e4cc89a30209036639680d90e510a364e68bb8851709dc137428984d209b402c828784f2040a142c7490e962f1a141ca9f15362a6454e81050e861d145e342819f9e2a847e8427f9432287c082427395d6259c56c420184722f7c11e41c98bca080203bcbb3176e08ac2bf820b0736072403b826780aa040a132d01f0bde40820e7cc01039d098e0fb8b4084c31aa45dc425f873e)) (q (ReplayFast.packedGroup 6 0x682256c4850679114604c870e879324d41e4442b8d521cd438743fb96b20e84216846f0ed610aa0f5c4dd09be12420decfd50379078e0f181eb03990c265dc830917c60c4a1bec5c5067d0d461a88e3d1c61037e1e18bba80271c2c06f8708801b00340098179066612a421741b99e16268478641ad83720df20c0c181035905ee0bd8e0081a7034c701437d88a20df20d9c4511f7105a60d983fb02d23bd2255c1b31de112960d98eee836b3dec0da449181ce12421fec58b176501de105807685770aec06e817301c50f6e4b383fc86330c5c18c43ad82ae0eb21b0cb5916850cd65ae85c8843b0d8419a4087843a039c1ed808689472dcc5a444a189ba137c07f449f90ba2d0a24dc29306150cd626e833489333de40da44978aca0cfa24ac0c10e1d124e5ac8b48892303a407f448f977612bc19e448d8ece0c1a1bbca9d12922a3a166c4d709b203fa0d8c2cd06ed06a60d481b104ba101c6ef405f80be2eca01ac035006e08ea229cf650467114c7ba8232884f109c7a4426b84d62ed2245c041009608ea022c03b008a08ea241c70d188a1c3a238cbb302e611c2240c19b17b606621b3c367176d11f6040810288f708dc01e823c88f338e472743eb88a20faa167c2cf17650a1e13b828688ef1dac52d425f976e0504610825e88eb2dcc153447388a23eda238c57f02b510ce21a8c210865082e5db8bb300ae15fc12f8031041511be5ac846488d7238c356870888cf000c081446594ba317c5314461943e0e8422fc003089e040a1a0c94b0681116e5ad8b4a811702240458bc4883f2dcc5a543ef945228c45dc83c306790aae39a82aa80d308dc034823a80bf017c5db43e78dc21c321bac10f020909565dc8255064d0bb6176841f1f4a3c6c7968f1507dd0d2617683e6859b107c1ba41bb85da06ea119c41f046506fe0df834882fb0fec0be41ad87f606b20a3c1bf028e0b3473241b387f606ca1abc3fb06ad05ee0df817a829306fc0a440d3837e034a124c1bf028e0922096c147037e04b216ac1bf028e0b520d8c1bf028e06c20d4c1bf028e06a20cec1bf028e067207ec1bf028e03f21a7c00b069d0b8e17682e2822b0bb408a42f585da0bd20dec2ed03790b7617682dc86fb3e941be43779f4a0dda0dac41f036906e620f8f7f0371114e7d28fa888a33e947d5444d945e0c1209cc139064500ae0c9802b0331112e09d826e8893096c7294447935626b4080420d97720f0c0e6820c887b35c439e8d6e886334c43708d32827f2ee479a824f027d10b61d08a60885724f4082442997660b4409d819088473bdc5db8f191e360bac77f8ee31dd5108678a8f1705d63b8c1c1441d83fe0b94113841c869b2bac56f400b837e0d340058ddf080d002e0bd800a837f36440938d92828f051c33181be883f3e0c5188f80883b40dc0c744198aee15121f9cbbb01ba0fca090c1d702410fce1f98bba81871cbc061872887a71cdc32d83d3189a1c2a20ac7390e762f1a12acc4f04a9104e39c88f10e21048e57781228823262c07b8988866b0cd4185431986322bac52d440f89520742206cb5917710fbe7958f431eaa0fba205c3b7020510262f185a882a3170419f413f9e7a3d447b240fd827e03f40a844079be6077c6fa44059eba11547af44038b6e16a213fcf5d04fe3d7a200caf315b10ffe49f8aeb07c50ff6499834086cb0d941af80fe87f73aa44a18eaa87ef1d7418343ef86e60e441ba8f7906ee06d41f743f5860e040219bc33706150fce244820e87e3055408143ef86fe3eac1f383eb9f6e0fa67e38fd88287050c08143e785c60b740ff82e5034e089c0db43e58d42052a1f1ca5b01e2298a1f0c65102550f563998c530e590f4e32d87370e1d0f4657581e6879f1cd435b872e879715440a943c98cbe2bfc4c443c58d7a052a064ca290cbe1ab447a8708818f0324063870a84c31cd4353870c83cf0e840f340db891a1cd413040d781ae036c07f426b84d6300413643bf95ca2b7a1dcc19517f6066a1dac65502550ace5da8277025e0e72056c0af015a1ca2071c2d1056503863ea87dd14b5001e07080e3000d0ece26784cd01fd0ec607f82a907550eb608c8137064502361ed80d701190eae08c815706450e9635487350e19079e5318a6112761db408240f994c203e452d41e183c2079c0e643a381fe0aa408843a1953a2a7c082439f83b6010c0cb439d976a09bc5f48270839f2ecc0e781ca86b71ed45768ae080670d6c06d803285f7134c17d4121824206621cdc1d703b607321cac13506450a2e27184e101fd02ae0eb81db02050236055808d051500fe5ac8b42806700fc0bb803287271b9c0a543919ed23dac1278f511e663cf21c6cf391ea50e1e79c8f4c870b3c4479343839dce3bea0d5cee71e0105f60be81aa8697392c73242e19c3e38d216fce1f1c7506c60d88e0e825b04b46f242db9ba2379216ac2cd05c23982166c24905be3932124c24905b638da124c24905aa3882124c1b1059a38420d8c1a9036237ea0d4c12d0352379a096c19d025a374a089ca2502260922129c10b10de094a16cc4bd09450b1e2c784ea80cf163c03342a18bfe172a09fc13f0695054609f8d5f02a20b1c6bb419d827e06741508d60822b045416c42f5822a0bd2171c2e305e90e067e68fde86ff3f2c7ee437d9f5a3ef21bbcfad1f75) (ReplayFast.packedGroup 6 0x24fc5ac81090d4602bc2a089d7088a0d1a0c7c1af031d164e7188146855f0b44157457d823204422adc8df0e190bd617a84c882cf096c1a582e102ce06a22a9c43d02f9153e1128592839316e41e381c8869306c41a441b782021d9c52d41a7834e06da29bc1b107220d22297c49101c50fbe771854e85bf165c2ad41ab9c36388c16f857c82c306ac29b8ef7070504e60b08138845f2eec254822e867304140e3833886af0fbc5dd416990b6154a0b1c16302d107fe0b18356835f07fc0d741a783fe069a1b7c52f06dd165e2978f428a6714bc7a0417b82f614ca069c0d30a65067e734819e8b2b17bc5da42d584120b52260c4c117690e061c08bba8273081409c45418a822ee227ec20909f90aee10182ba898f2bd426343db93560f6a2c7c58f17690ba6174813e89af135c5da459385060e84354851e8b230ca418540e382b2038a201cf031e31089647688df04490dee0d88f6908050de61bc837a8b1f38c426b458d83fa13320c0cb970999051e0a381808b172bac49f8a5a855f0ae415745878bca153225dc2ab09760ab21a4c4991f7e3ebc140834882af11cc7d98fc71f863f647ea82dd02ad14de78b85368af72bac3e285010ae50e061a9840e85cf15ec21c422797162bbc47b844c82af04540dd81ff05ce06bc113818e8237055c08d42f5821e133a0cdc3b90336049c52d41a99a8e37346ad843d035106ce11981b31f8e0e0414082f4818b031438445779b9a2ecc6f084070aed160e77f85788b030d9c2078bb68afb2ed412d8e4e88ab3f3c5508fd0848f115412344c5898a2eca2bdc4e308fb00c423e45319bfa14c209cc119027115e678a853682e305c41d0457785b60972219c037009610ca2bacbbb07b2103e2078bba86cf0d9c5dd457395b631b456f457195d60d346368ada8adf2bd416142b184d60ac4143456d878615ae0e682bc8ad309641a241b99e163c340dc899d178d159e7ae8f5f080a091a1bac2e7044d0b562f282d4848f287c1ba4245848a091c2174565801a12422b1cf0b076e3c32210c4210a6d15065ac854089f724fc27d455f857205642404435976e0cbc1d481ee857b10e421a832f057915765ac8b4a8ab73d541b983910362100e24c837f08e63f1c17acfd905ba0bd20cbc1db005a065a030c05f00c10fa6199830a86db238c1b642d5859a100a0bec2d502f90d261bf847307d20d222acc65b131510c65cb835a85d33cfc7a882e908623d922a9c75f0ef60c1a2a7c3830709153615982be8a97196439b83448a930aac1a240c5818a1c321bdc37b032d151e514893f1311150e2028103089f3d742278f5e899b269c26644219dee2edc7768eff0841060e51a818288bf043405541bd9fb23f0c0de82f484ff3d747af840508be09fa2a0c93f051914f605880b50eda10b2289c93d0a2514ee49e82aa8a3317bc2f282a68977314c399448389061c3c33181928863093c79942e585ca089a1b6c6ad019210740c94265897609941b641a98a3210c40d442ed89760994176434984ca0d221c2c4bb0709051e2188519028d0dbe25d836e848312ec12042498862146412442d58862146416a40fd886203f212ec51904b90d3e28c834e801714640058e171c5907fe13281fe844f0994113453789763caa299c5191c2914c628c8e128a5f12ec796452d82662b8220eca290cc61c2217ac26505ea1072295c25b1c5d14a606e8bba8a4f049c52e452595da1ed456c412d8a3210c4096825d080d0f8633383e086970d2c0c0452395ea2b6224fcb5b093d01265758ad8805f0124017847c896b12d409444db824a136a290c5eb176909961328bb485af38fc16b41e3972e2d1a0f0caf3043502f60f081e30179147e3868c470e2114765a383050441057e0af8bb28237046c1ca45199c12084c7054449976a38c471e844889fb179427e4513953a298a288c2870206025411f450f953a1192286c43717d210e223cce1b04b6388c23c450b823a0442283c287073914165db857f06c60682281ca31067909c61438270833b10c40ce44d79c4a38e426b450192ce25a408044ff813208da27ec4d107b2100a27dcaeb14c5067621e819c89f325cc4ba8708860f1f1418344f5952231f45494375889e28641ba44f180d6040a25ec04f04d10abe10182ae80830d0c0208312830312f40c0417d897a05f20cfc4bd033d058e25e816289df2d3420a437586ea040a195c32b0615015602a8053033113b62d685b1019513ae09d852689cf017c0ad44e3887200e421740e38572038a1f5ca290cbe1c221b6ceeb1e0a13841ac8f2d06da3d041b88f5503623da41bf849907d60d22270cf050845137636f88e311b9136e2e3823689b32d745ad823689af096c72744cf9e163c3405d840a899b2d6420f44cb81321c2212acbb91402095213ac27b04ea2f12264cf0b051e3c32263c3fd0a662b72262c585176d130e2598b4089830e7413b82be897f10ac62283a4897b39c41648e6e81a7034c6f08de889773c8c2598f2087fb0ff45db42d38dca0ed20b3c2b901ca059c16944b996ba167c5a34025804a066a196c32d061512de5d9815d02b5032e0ee81d9178901160818287012a01142458035019512b65dd83c309520e1e5dd83530959038e10180e285d33d947b382e91e920e1a0a6c14d02b512ce1ee8bba84ab24f412a44b18cde))) (q (q (ReplayFast.packedGroup 6 0x2ecc2bf810700b60fd409e84b6813b02740fb810b136205cc0fe81b515e63f845db8bb5041e2ecc0ae8b970afe2eec1b189a7177226cc64284b305a20fcc0ea82e90dd60a8c14b849111ce197c0958763029d04ae1088045000a0c3c155816c813b06d420c8af31fc22edc5da820f176605744d989b102e604cc2bf8bbb06c6269c5dc84b3013a25a432b86e90256017c0e781df031606340c381d705a20fcc2d781d505fe0a8c24888e700de01c43fb82c5042e28c43b783a30a2106d65798fe1176e2ed45d989b3136205cc099857f036a25a432b86e90256017c5d9815d039e077c473876b0fed06d64d989b102e604cc0fb81fd036906f67d781bc83ab2eec25481f482e72ecc5da8172829f2ecc0a7865f11ea07543fb813d03be06420b9cfe102e60aba219c48708fe032a11ac279046910664d38bb9095a2eda0a1cf5f080a050a208c0790281103e5dd84af0679102e4b483e1074110064f689f10e6106f67d981bc87f70aac08286b70e610fc60f58418875f1b7416987190a3d0ea642e8b5b168d0e8e0408308837b3efc14081bc858b040428082c50caa1044155870a8703015c0e543419286263211ac09504690cb6187832c804b02ac081802503950b4e4b4813305a50aee22682ba86730b4c02f8471176d0a3e5d9822b00ee0434082828f0ab10c9e5d981730afe0b441104305977216e41e683428443073c0c880570441009e0c8802702b50106020847d062509c61388bb485cb126c07f42e38f6a10020c7cf5706e606c41bf82e3031e0b9416e8fd91f8e11cc24c824f849e3da2108cb5d0b722d1a0b6c3450e221c2c04c8a3106850476101816d023a0e52034c2110b7201a2144c9350681099e42e845a8073005401c8288806300c413342e983ae04bc0c8420f976605742bf825c836714cc7aa8f6906e212640d68f3d1ea23d940d9417797660564107404b837e2ecc6f08de902ed00f6025803d06410b6e1b3804885771054385414b8d66052a06bc0d7177509760ed8057039d048e4768b53024509262b08150828f0f34261408d833a06fc6f4853105b609740d58e1b0492051c295834a800f001c1b18bba800f2eec003808d09aa134c5da852e81f70acc07d8598800f02345da800704d6142c297425f8782102a117c43304d908261048bb482ab2a7c54740c7828a16aa046cbbb172e08bc5ac80c70afe05545a18b4904262ed42f782d105660234197825f057d02360aa808c85632dcc5a44201927a143a0aac8e70dbe031c25983810a9612a4576820107f502361178b59172e2d0c1098bb50952031c2bf893f15fe07c4237825f0a0a03ec0938aa1050e023405285ad056604bc0aa426b87ae0ce2128c0af0e6103ee1d480fa84732bb40b7422f8aea08bc0638bbb16b22bb4473854b09520f641008086845f1bac11742018dbe239c06d833c818f2bfc49f82011452197c4c388e70dbe004c06383fa844304bc081420f81960642100c93f172e15d420784b316b208e42328b43169221c45338540834b23a418240d781ae083a0b7c76b153e0b0a07dc32f05e5038649f80fa819304f427a40878742298428982188067239c2a44007800e0d8c5dd400797762ed407086df11ce00cc00384f709e612a42bf80c907d602641688203010e080417d827900b605ba070c2bb1769001e5cb84a905d2250c5ac8465000e0aec5da400791ce1b7c2a580fb0a1e2a7c54c83a105561aa425f80db068a28b451180e1000e12cc19e4007854e08844808007095a0c9a0aac1a502a909162f484b481f703ec32f8344806700cc5dd408d86c21464109826a806715fc1588033183a16ba019c94308de2a7c54e83af176a250c174846f15422e5c23a8b5904a2084c04685370a3200cc122812708ed0916088824480672ed41588033011a2d64254857f128611dc09385a307450ebe47386df0556197c1a242b184a221c443789430b350916254805700b605e407f858305620ebc0368c01048a069405283f084a31ed41284551849a095c11e42518afe09442d785508a170814285435b8e62316c395425185d22e5c4a1846f16b20d845a389ad14e2299c128850106b508e657f876503e10806100823901320faa2d7c1730a8911de5768a5a860b289c182437b9dd61384782853306b23d541b7837306f511d64d3847481f7197c5148b5915fe119423b898701f60aaa182cb8d16aa0c122cdca290b3516b608181c100ae0e9a2d5c13d02b505de203853082df05dc0b780768b4701b40d045a180ea01f40a0417195322a6c0b8459f80be01743944587976a178c09d826888972ed42f1844a89fb161c5da43f780ea01f414841538aae054a1d7c01f075d0ba627e8bba836b1dec1fb417782ee06820abcf4905d20e4411981b502ad160e14285828b33097c15f4583857e0ebe03f82bc84bf015c1d7825e89fb0f645da858306c61b7c473854b09fa2bb42cc459b8cbe2bcc28089888b3312a41fd833d146212fa2c1c3630ae900ce02d803282ef01b407f817700ed1506280835a8a6f12cc207452d95d614b2176c13305f10996781835904823bac1328eff080a133c17644c98cb61cdc38544459f5e3d247aa83730a6d0d1e0eb8480817f02fc223433986be0fa2175c4cf021a1322146cbb71dee0bac2c141af8d520ce2084c6a316b224fc514828d0786) (ReplayFast.packedGroup 6 0x1cc01180fe84af2c0c54a411d872a2ed208dc2a3177604740738bb706ca2ecc08d8bb4849f1a9c28f411d823a2eda115c9b307890196032805303a5011e02387e30325089e1ef84c2824b2ecc0ed8380823b04945dc8bbb044e124408e8bb2844f0c5c135421989520d5a092cbb51776039c074821902490886060834484330f6416a420387fa03ea092c5291776080c5d982a3054a049410c8491176a2e5c074829f0dd60a5c0bc822106da089c0c9802b04562ed42a682870b2a0bbc15b80991192107211acb97056a128c46481fd16ba1954265823684570c4419542279452239c579865f07d62edc04c826b09520ccc17789430622016c14383c1130d08865db850904d5080e0928bbb054a0a8c5d98219176e03a40bc8203092108661ca8bb4842f37845d98d47087a04b20cdc65b0cc6041422f819a842b09040d94213846611cc7e381bc84130d845dc418f9dee3c0c1ac8f3504822ee45db8ee31dd60dec2118eff1eba3d7c2028533141e063c79e82f50af1081e5d9839b03a508161e381cd0875080e18a83e883a72ecc0c88bdd03a5047608e8bb4826301dc098810283172d6c0ae415f82be0ff40c541f591b223540ae41ef96ba2d6420483cd177107b67d78f5706e6093c1a440f7818e0e84232842d01ee08620efc0ed14bd015615f8055098107564d3855c83a30a8c14b823a839f082427e41c1976e0cbc02d8081014f14345da40a1814e028409383f4836b07dc15a41af858228ac19e40a9816e02a405a81ae82f705ec6f980d3029237346058df4835b2ee4515849c81f703ec5db4109935a04220d2c221176506361b183f08137026c1694039803a00e20c5c25d1765061e1748bb282e70d8c16d4123945e048a0a9c35502a50586102857c82bb2d1c6428b42829f2c040d2414b96ae089a0a1c1431eb9027e04f80a716e6098a0a2cbb302b210a2095c14504d1044e197850c821b1ce42ad410796060efa07cc70d0592120a077c1cd0a1900a61798029034102f65d980bd064d03ae34d814a81af0264351830481ab2d6c0f3405180a212f2063cb5309dd02760d0815b00e2013c24840958742297a047c07100b501ee0e0805a80ef064401384f080b72edc0f78bdd05e5009639a80d50e6100465048a33022500260b98009190a2edc25989a717722ed44d989b10266004401281f7021621745cb8bbb1fc20d8c5d98aeb16b612343b38b4700b604f402f8bb302ba15fc5308a5b01f203bc4a1807717760d8c24481d101ae0e64272830a80ef1b7c47182ab05a2147c0c886a703be041432d84c912fa0c9202dc4d10795009602f82d2802305cc004885d1fc22ecc0ae89b3136204cc5cb8bb70afe2eec1b189a7177212cc26e80c707e600947f08133172e217447184dd0dbe0d8c08389690caa0b4c1d783e10e321a9c385821501ce00445ad83d0804b0a6c0fb401185f60f2a004cbb517660b440b986df08322ecc5da8fe102ba26cc4d88133176e15fc5dd8363134e2ee464284b30012084c43781fd0a020b4c02f84e7039e07a409e80110b7e1714575837702aa032c253850500ee0594086840b151d004602f82b917663f840ae857f05d2083c1b18bb9008a007425480768013269c79a84191dc637845d9840702f602746e681491bd214c471484491c622ed423c819f094a002c1a881ff17763f8470d8bb901d612240b38eeb1e0a0d6412084e10a66351c23f8a31090e32140b98b97042226cc4d8813305722edc2bf815d05d210f412d820f1ee212cc0088bbb134e2ee4075847f090e32140b98b9704220ae45da8bb31fc22edc2bf815d05d202741b18127046a00940a7805b039e12dc0ee85510012032c13a845903da020c03d40118256023c02f805d05a6356c0fb83f502fa042c09e816103223cf47ab83730022080c022408f9fc204cc0958aeb17722e5c1088bb30afe0574174820f06c6073c25b82ff027a0c1c1fa85010caa262c4c48943011e0edc0c3814101fe01e40c6408f9772040c022809504ae0c84004818a811315fc1b18bb901122ee414a85bf04f60a64022823d011e168422c811901fe0c240c38a311315022621981b506c62ee40658433094e08ac04483bb035906d62aa837c835b0d04184415586c62ecc25785050a0605940aa828e8023101c70d825b0912351c0be8fe10ac6115400883851dee0e0a008c363071a3dac24c81ad03aa0044187821d065216447df82e505f60dfc8068faf08e63f1c0e681b50379075615480ff011e0a6421985e9001106d67ae8452831b023c190418b88ba032a0c3c3b70652050203dc07b0281053e0478207046d03ae4d38bb9190a05cc5cb821105722ed45d98fe1176e15fc0ae82e9041e2eec1b184b3030e0254047810301d6016c7f084b3176e2eec1b1840f176605744d989b102e604cc2bf8bb5134e2ee4095818b02662ee47f0813d026a0fd407f82d3061e0ca402f814f0625062e25b819100be07740ec82d303ee042c07f830f0b220c4c29a845908ae0cfc5e2418797722e5c10882b917663f840ae82e906860c7403f8203008903ae5d98fe102ba0ba40e785a106260104208405b800a05cc36f8b9717763f845db83631766269c5dc89b3190a12cc4d8805f00ba016c16981f702161d8407580ff05560c3c194821d08020b945478a4d168d053e04082168257)) (q (ReplayFast.packedGroup 6 0x35e56c88d5045604ca01ecbb900220a9414f86eb024e01345dd80e901ce039424881c3004601bc038803d0b720a4c06b88cb118e23b446680d9023e2bac17c82f107fa010402f83d5050610545a68a6081af01cc5d98bbb009a2ee407481c301ce008c248806f00e200f437582a3176e05fc000829f052e047c0b588d502662ed41158bb70132035c0f0846303cd05ae0398bb303062eec0268bb901d2070c0738023092201bc038803d05261bac0b58001172e2bac46e8ad912d207f2020c1a10282072c231804083cf177c2c4812883cb0aac25d816d0a3e030411441e1976e2ee42dc830504760c84231848704ea016c1de8081008905ae5db8bb90b72049c00882a505460a7c375829711a2234c0328bb515d60be456c83fd024a011404a8099060a0c84231814a812b147c27c87370e6a025201ecbbb0dd60a7c15182a500222ecc0c180e5009a2ee407481c301ce008c248800100de01c401e84a9176d02861fe8b030282031c02f808e807b2edc5b98b971776049c5dc833d00b628c4575816b023e066415a815d042226cc09981e112d21404050813d03a600f41ce41e1969a048c5758b9701b2012457085051606017c06383b507aa07dc05088c712021dec26481e0807b08c401e847d064107865e38a3307f506665cb886f10e207f4280852d01360ff4258418980ca040a0c3caf515da0e7a0c1c0dd17750166032823f00b201ac0e94151976e3bdc2678368829b2edc77b84cf0805041e39d8a330e5d03ae4a481050556041c075412180be0ff40ad403b9dd600ea039c85d177603a4073807305262d6c5b981e280e72bac039410793e227b439740738dd600440398bbb01ba2e5c08388e30a3e1a8435380ad15b20be42808169091a1d9c535816b14be04144b984c8815b0394152829f0dd62344099857b00020ff424880ad009e314c0ad811b80be1cb2083c7370e6a2d6c1e840d996f224345848182815b0394152829f0dd61cbc399822300be0272039c011054a0a7c375836700e614fc0568af50ae60ff45dd80e50922013c08388d3171e2e5458180d8820f14fc1b3857307fa2b640ad88d100be041c4f789f503f5041e1b3828902661af41f240ad80e60d9c00882a5053e1bac14b853f17760374072849108da013c05688d3171e2e542b883fd16060362056c04f009a042c29f83670a4a06645d981d7032600ac1b68bb9015a0d9c3e38aeb15b102b60da836711c62bac2b881070cc62edc56c83fd161223440ad805f072e02b435e86a10e521ccc0f9841314661cd439b8a2f023502b60808289176a27bc05685e5040903660ad805f01b2314c39987350241036639680d902431cdc20a8b6307a1046e5e38b6303cd01461fe814c80770a3479e401984ee0792008c01101ce2eea008c019052e1bac14f82a302362eec07480dd01ca00ec4d38bb905f626c44d98133172e0b3415282f907fa2c24581805108d228c4231809d00be026c0fb81fd02ba04845cb88e302d2098426e83d3020a240400881888243136c04c89ef018e023a028cbbb023603a417d8b97003200ec4d889b302662edc259805115ea2b641b384a90679014608d8bbb01d2006414b803b176e269c5dc84b302a20144085836509520cf2028c11b177603a417d8b9700320a5c14f803b136226cc09982a505f20ff45d98bb7134e2ee425981f70a02026c171805f09ce04840e5804f09220d94037807102fe123c0a0805101950236203808c811f147c463872c80a316ec020403b85f60b345cb82b511aa21bc4388501009100b6254833d02f2109c2128050803300640738bba8033006446a88d7023621bc4388bbb01d20bec280804880330a9414f8bb30032075c5db81d3025e2ed200ccbbb00321ed43e387c501d2046c07382a5053e0a5c5db84a900762edc5d980e702360a9414f829703b60ee40e9802d009e1244011808e80772ed45db82cd172e00ec5dc8b97088e00fa0a5c08100b500ee2548bb3059a0f0c0d981cd0b2a17642f4850d056e01c419780ff0206013c0e984330492083419e80cb00760e3c1864019977603746a3819d037e034c00580e51ab610f40258e2906a203a408d80e7059a2e5c80683b31f7e0bec7f08f49054a0a8c14f86eb1ee2061c00c8dcd0352389416b81e10b2a2ed471884d7033e058c17c8bb31bc20ff45818407176e3bdc092854303662ee4799814b042a2edc254835301f5085670d808d1dc6096c15f817d09563bac2b1842109c20da410a41e1977603a408d80e7059a078c5ae8b97056e2ee42618297053e0a8c15282fb030e0be41fe8bb7024a07340f08bb709520cbc2868bb483c32ed45ad8044836712a42b6414b9452052c12c8300829f386c046825b02fa108c21081b280330a7c151811b1776037407380e905f60b340c38b970dd6078400c829b172e2ecc5db84a905c60be41b38b03029e08b40e0429b856e078c2618bb916ba073418f8313064228c404c82a883c32eec074811b01ce0b3414f82a3054a0bec0c381e1009e1244011817900e20ae45db84a9053600a215ccbb5172e040c0528299176d07865da839d03c20ff401382868553197c0fc414f8cbe239c0a7856880f72edc1a9807a85370ff40f04299895200342868595039a0a3e15b8bb8830f0acc5d94121972e048426381871769097603b839c8047) (ReplayFast.packedGroup 6 0x125c04c810304560c6c5cb815d16ba2ee45dd8b73013e130c0998313176e024422b8173091e2f1200ec0731c360d3c0c18d47033a06fc0698e2706a2356c21e804b089206a40d5819f02c62ecc2038dcd01522eec0188a3101d23dc400a8b97201a0a94151829f0dd60a5c7718aeb00de28a42528bb91e6a023c46a88c9008201245708bb51c620a7401581eb0a7e059c28881431f7e3bac00e80d916063c142708bb702a237841b7802d01ad023e0188a2500de005409180a9172e060c15186eb052e05745a684d9013208ac06c809f0a5a2c0c04740d7829e002425180cb89b2031c04c851e81532eec018836704322eda050cd5b042d023e0638bc711be147a018c015172e00c45ae815d176a21c443788c903ea2eec0c1807305460a7c375829715d601bc264850100ea2b645708bb903d62f8c11f8b7301b22c0c251827d03ee0ce432a813d00260aec1d0811713b62a3a018c015172e00c446a87c50f8e06d2018c2a3052e01cc037823701322bac0188015172e060c15286eb00822b8407c8b7301b22c0c063815d1692232443781f70caa07ca03ac015172e11d2037c01115d6049c0f8803c808314d4291403183061bac151829700e6004400a8b97008211d401e82370132043411e847b1e6a2ee406c8f711776386c6a3819d037e034c7138d5b00961124806834f06a22ecc091896712d208d45db8ef703fa06d400484b302ba2ed40858b4d04b609dc2488217037201bc0d58031033e3b8c0b184a502a20534120853303da3cf42bc8eff1dd60d2c1708e3080832eec00a8b97030601cc15282a3053e1bac14b81eb008200f411b851b0a2a036404c810d15d6048c4b3896902b607f40da805f02ba1f145a682f1178e1054519808e80832e5c4d38b59056100c65dc836702fe2eec242897b091e0c4c0fc80910abe125c0654015802a2eea00dc01f0036047c055855e802b0a5c0398bb3002a0a8c14f8bb5050a047c13b859d047900560c186eb00822ee400a80310e6e01d4463865b068901d6375818301ca001403c8737016212ec0608345119a1332018c18301ca01045dc8015000a01d408286a90d6e0aac37580310a3e231c47688cd020e03642a74031802200c203cc7370162233c4648221097501d65dc8011153e00c65ac84fa802b010400a810300062ee407380e90516039414981831766004415282a3053e1bac0508079006217945da403184de09b409e804f015e12440118071006205ac54983a10d520f3c51a807480f32ed45dc827d00f22d645dc4079800601e427d40a1976a010400a810300062ee407380e905160a4c00880a104fa01e45ac84fa81432de42ca810300060394073818317660a94151829f0dd609bc136813d009e02bc248802300e200c427a83a10d5205ac03a40958abe076a03cca9d153e0e8415586b7015101d654e8a9f0556041c112851e80632edc02b8030802b2ecc14f8015039d010603982a3052e16e40208015003a01145da404181ce03a41458b73054a0a7c020800506ee0254081404180e616e40c180e501ce03a4145829300220a94151829f0dd60a5c0ef8bb700820d9c011835308d2042c026804f046e048404c807515d62dcc1e68a9f00f22bac32a8b9703ee0a2406b40798a8e01e44a18a5f01da2a3c4a58b9701ad01e65db8207061101d615584bb118e147a020c1df07fa03ac1e680730b72060c0f0801115d6060c07281df16120ff40758073054616e43758297153e2ed4020894300fa01d41fb83e314be049c11b8099014101060088a9f03be0ff4075804116b213ea020c0e701d20a2c03982a316e60f342dc829f052e00f4020823d02ca01e413d8a8f061204f4231848708fe04a40bb41e1855607840f28aeb01ca039c0748293054a0a7c37588cb118e233425d827315b204844b4804f0b1a12440388040812b04f404a41e58556060c03982a30dd60a5c28f816d01321bfc32d8237020a0e9401e41e181ca0a8c375829700de16841fb849100be013427f808e8253177c09441df81ce03a41458b73079a16e4149801103be2a7c27a8a9501da05940788aeb14be0b0c4a1804083bf0aac0c1807300220a8c37582970282147c04c8237024e00f44e4858a8283232c46682f881e30d9c2b840eb81ce03a41458b7305262ecc152829f0206000c0788491004601c40a0813d176e015c018816b01d62a4a0a0c29f054a2ecc056403187fa072c018814081d701cc2dc80e503060a8c3758297074203ac04c86a9007a08da0b5c8d111a60be2078c04f015903ae35b8a9f05560f3c0838a35044a147a056cbb703a6076a051c3fd004d02564a48a9d152a0ff40134041972e00445758bb900e60a8c07380e905162dcc14b803d0b7208dc04c847b05262edc0728183054a0a7c37580eb07fa049402081030146252c1398935000a02b41558a9f03be2a3a020c297007a01cc1518bb90b7211ec0c180e501d2039c149828b01b200445758bb316e608dc04c8bb7054a0a7c37581250082040c02f80050136035c04a8b0305e22a642bd84f511a2232c0b581e4812b2edc04a805f118e232447683d509760a0c078876101da040454786bd078a27b42cf40f1818e298204ac51f012a13e415580f1018e298a075c2f90ae215ec46888d51196147c04a87370e6a0e8454a84f501da03aa0b5c0ed0129)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce439d82b30392006c1d0865f15da00ac5658b03161203dc4c5402b976a082c2b585950bd62a5200dc2e304360bc413989691612031c0fe851c802b0e7413c8bb4801304dc0c881850645001606a873500e900065da8001002a0a8c5cb8bbb000a23543e287c703ee2dcc00d4005976e2eec5cb817300022ecc2c280dd00122ed409d802b002a0a94151829f0dd60a5c013804900be00dc0168bb70b0a2e5c002833107ee0aac25d829116e6233c46380830102075400d851f09d612cc04c84b9064100b6016803510de21741438b73007a26c404d81f6807b2d242498b5d177202540224037853e0a945da8bb3000204ec5db80490b0a009c5dd8b9702e60024015801505461bac14b8037119e00d45b981d500362ee4259832d007a124201bc05f0b3e12ec057800504e100d62c28bb50276009c016818b02ba2d741388287006a062411e402d976a04ec013844b0b0e00dc098401b968207bc5a5400981ca2eea000cbbb011200445d98e31176a005415282a3053e0a5c06e8d47033a06fc069800b009638a41a88449172e00b470d847904b6067c5b981630002269c4d989b100123dc4099803d092201040e4900d176e12b477184a5003603946ad80dd042d006e170834b0036084425480688003022400a8bb503920002034c333033100f61ca8118800301a4151801516e62e5c06c80dd17662ed43758b49007a0ad45ae8b4d16a623245db81730062124400081fd0caa01bc03684a9033101be0b683370e6a05c412b841480d30224151801501d22ecc5da81c3006100b6471802b005a037400886eb16b601a405b83d080d3041415586a70a3d00b600180b301ca2ecc5da802b002a0a94151829f0dd60a5c5cb8069119e235442e84bb176e017c333817305fa00c4016849080d303945cb8b730dd60a8c0088bb50112037403c8d47033a06fc02580d31c5211240058351176638c414f82970142135c0cf8163013e2e5c0448b73028e1bac1518015176a037400180e701d22ecc14b8091011e02640548091011e02645cb80030166039406e808917662ed40158015054a0a8c3758297136626c409984c907a6231c0378bb700d212ec24881730cce00b2054c41f04ce2d7403485a903a201141268b970992232c1d88041061e16445db409fa01a078c15a818b1ee22d740048e1b04b60b841a584ab176e12b400d409580ca08f2048cbb71766022437580dd01ca01e45cb8095136626c4048813314622dcc0a382a5053e05cc0bf848f013e13b40e9813d091a02b40fb409f802226cc4d880891656238c39b80dd0dd602a406e86eb0182199c0b681f702161d9c04f40a991c62bac32d809b015206da056c96907c100ee77b84ab1e060d6421182410a663d541b981b106fe3da424c84731f8e3f6416e8115034e0dd40dd8fd51f863ecc1198f6500763d42054c94302d9027e18c849081232dcc0a380030166039406e8bb50056005415282a30dd60a5c1088090812b2dcc0a380030166039406e8bb50056005415282a30dd60a5c20f826716ba024604888c700de12ec2488bb70cce0a541af802c812328c439b80030cb61c440b6809900d20c7403f804480f302cc03c8180811302240598bb90dd62eec06e80e500f20602047c0b300561bac06e80e5018a231c39b8495097502265dc802b038e02245dc8b591772269c12a4089820a2ee4354893f14522d64160407591c6093a039cf5109323d94109406f82320472024c049176500ae0158bb4809316140ad404186ce0dac024403d972e23543e287c704c500ae5dd80e700562edc087801500220a94151829f052e00f457580b50162035201ec13909220d940008b97098a04945d9802d0276139c04d402b80562eec073801115d62ecc5db810f016a02c400a82a505460a7c14b8b9701aa00c42488365007a2e5c5d98a9f021e1f1c01680ad02be032201ec04915ba25a41fe8125005900c609a83aa805700445db802b002a0a94151829f052e2eec07480e706c61514018802b024a2ecc1b1854515d6043c0a281e9030a2e5c02f811101fe000404d8b7303fa07541138bb9043a0cb44a1851116b60f8a018c557176e00ac0928bb306c62bac08780b9016a02c45cb8b7301aa05842978001005a026c4b4865500be00742a381cb1772070c0aa8089176d00b60008b7303fa16341138bb9042201141878590805715fc5d9401d80be04f4238401b9e6a3bdc781835904822ed45db8bb91dc63bac2118eff0a660acc0f68f3d0af202ec2b18044802b00540728bba802b00545cb900d00e6386c1a781831a8e06740df80d31c4e0d440088faf05460a7c37582971ab6012c2248bbb1ee203a40188a310152006c47384310a4a01d45da8e3103d614fc5dc803d04b611e47df819f050203645818163042e2edc170802d069612ac06584a30012063c2598bbb09520e1a00dc0731766007400d8031146200545cb82a30dd60a5c0378a29012a157c5dc81d903ba00ac0398bb3003a006c0378095028600c44bf8f0d14523cd45758e1b069e060c6a3819d037e034c71383511ab610f40258449035206ac0cf8163080e37340548bbb146203a47b88015172e4034151829f0dd60a5c46a88c900922b845da8e3103d614fc0b38fbf09560364581835d176e3bdc6f08241005a3c0c06b402b82ba2d7426c847b047a) (ReplayFast.packedGroup 6 0xd8c254805b09c607041738326804b2e5c6f0817b00162ecc2038dcd029237a42988e2906a2356c07e85771c4a0b5c0d5819f02c6096c70d8001053e0a945db801b0072083c2a1857f1f7e403477b8011050200340b28f491f5e2eec7b880dd06c612a46a381a1087a017c01e84ab1e060d64211836f06e206c41bf8e3102fa10842cb8f55072212642398fc7037a08cc09f8b5915d628a41ff8513004900e67df900d17663bdc6f0817b080e37340a48de90a6238a46ad80fd0aee389416b800b06a2004414080011e923ebc7f08b9700ba2e5c008800d0dd6127c1d480f514f600e417c405d9c3606ac12d819f02c638c4170834b09563c0c1ac842306de2eec7b880dd05be351c2a9842080732d6c468813301a2030c01c872e80af386c12d817c8087101422785670156010c2408195024e15ba009c4fb14d2004c2c08570802728a40a083a5002500ce4738465047208042a580330556041432986a9097e04044dd86b10726233c397400980122eca012c6eb055a0aac46383e709920094082404d804e141a022c8e701c100f66f08bb31b9a023201cc73507a100767718aeb176e0d4c256833d06ae2ee41c4838b09f6162c2898a9f024e0aac10f8192802713241d0400d801a03745dd400d801a01a45338595153a2a7c009801d176e2eec1b38b97054a0a7c37580e509520aac01c805f013a14e44b382ed04320be40a0870d11a201d200ac00109522ed415282a3053e0a5c21a803d009a013c2408015015500f625484910aca01c4052807a8073039400082a30dd601b4398804f00710076006806914ce16540098bb7003a03945dd401d953a2a7c5cb82a3053e1bac155801d009e011400086eb11a200f2022caeb15c10076134806d015e017c3978471003900f63978bbb007302bc2b2401d91a22b5a006c069153a2a7c5d98013054a0a8c14f86eb003a003428a851b02b62edc02e82ab008900360098069001a2a3409e803d153a2a7c5cb829f0dd600e40728bba80730aac01c405195da086a01ec01300d2007401e40458a2a146c0ad805f00d900f61b3800d153a2a7c5cb86eb12ce25a45dd81fd01d2039c06e80e5055600f414982f902820bb446880750a3d00f606e86eb16820adc5dc804500022edc2548bb3054a0a8c14f820b007901160a082ed019e147a00ec01300d200340088a9d153e37840bd800b17662e5c14080011e923ebc152829f0b4a145c80683a91f7e2a3470d813d1c4e0d445dd80dd01ca351c6ad82cb05560674096804b035611240cf81631ee201141b3801d0b4a2e5c4b38969176e07f4256828e803b3b8c4b38969094a2edc77b81fd03a608645a082b70986087c79a8dcd080e076c0eb8593003a169400082a3053e042c4378491176a0acc0388be90531007613285011fc2034400e835a808b2e5c0098bbb00d22a7c54e80e50556003428b8a8d027a0a7c375803995d60d345708539096e234408d400d953a2a7c5cb83fd0072013c0068bbb0b4a2edc5d98001054a0a8c14f86eb01d2039c07284a902f212441b2809d00e2017c02b80a7055a106c5da82b3119e0a62006c039009e2edc1fe8a9d153e0004152829f0dd62eec07380e5095212441b2809d001a0aac02f8250807b2ed415981b3177500e654c8bbb053e0a9402883fd0322028c5d9812116122e5c00082a30dd60a5c01e85a500720112034cbbb0022004c0378bb900d22ecc00080e700d6013c28d849100462a44547807107fa16545db8bb5095204bc03b406b8022048c07280010dd6004c0378bb901be01a45d982a505460a7c14b806b07fa2c0c58481210146064403c85a5008901e607282a30dd600f412c806c80d7000415282a3053e2a4428a85170322009c5da839d176e01ac0d94077805206ca034c00100220a94151829f027a01a45dd806f17722ecc5db8bb50566074c0ed81b280eb0334397406f96b213ea01ec6eb05460a7c1528b97000200e40378bb7095206444688173176a00541ce806b00ee0af4197803c80df1ca4057826880db1cb439880af025500e62d383dd007101a609e8bb3172e004c00082a505460a7c37582970b2a169428b8a9507fa2c0c58480510242028c0c88bbb00720f74022cbb709522e5c2ca83a9008212e415b8bb9176a0acc02281cd022501065db84a9119e23543948173176a00541ce82b3015e0a1c1978437007b11f4179403996922d0406388cf0e59004e0098bb2806b0d9c1aa8ad68027004c5dd402d87fa15fc10d4013976e004c5da803d054600045da8b9700222bac06e84a901ce03a4152829f0dd60a5c5ac893f14520f6c28984fb07fe00b4248836502f209ac19981990a1a0acc015803900fe066c2158034807b2ee4018c00107860a8c25480e7006212441b2826b066614341f6833c806f00041ec82a3176a17942d48b5d00222bac25480e7054a0a7c14b893f1452144c1ff802d09220d94135833300b601f427182b30336097c4c34035800212a41d081c108cd00b60188bb4805716542f28b46803704bc0eb81d2802703745db80010952004415282a3053e1bac009802b17720f0c1c3401395da197c0098bb916b2006a015c35311ce2bb4254815316b2152c04380db067a0f641ee824304361654101401b840205bc01940138786197c47387b515da12a45cb8173176a086410f80130992)) (q (ReplayFast.packedGroup 5 0x16942ca800d044600045da8be9177600b40078bb517d217642d2859505460a5c14f8417000e005c00f801316b621740f14017803e005c5dd80e501d22ed4008800d04460a8c14b829f17722e5c1d482b711aa0a1c138801902e6014c19e81a1047a0184049802b0669001e5cb800f0b2a169400883a90002105c5dd80e501d203745da8be90bb200240068223054a0a8c14b829f000e2ed421f80270052008c010400797720adc46a817303420cf401482f3010a020408182710916013c04983350b9a173c03382c705b2018427481ad0346001c1bc402d886e12cc1e1840d048500ae15080628043013c0264013976a005c13b801304e1003e00780e51775003e5dd8b97001e232401084b307b20f0c1044021801e2e5c4658173118e003411180010dd610bc2718439015e00ac000800d001e2e5c465817311c60a8c14b829f044610e4014802080572ee45ac8bb900520684179805f01021ccc08187370dea043c123853b035d003e006822300020a94151829f00562bac0088b5901ba1bac289800e80572ee41e18439087e2ed42718bb304ba069402781a3025e0b9c01183a680432ed421f81cd09820a1c009c053047a0fe411f400f945224fc1d284c907c60412004cb97002600242488bba8013003c00682230056008414f82a5176616141518bbb031a0022015c29f054a2ecc09b81d3021600442c280010676003411186eb005a0d9c1798bbb059e259c280819902122ee41e182e70a2e00aa016c223176604dc19d8bbb069a29b40378bb90786081c053402b85460eb42488bba80272eec006835f00020f5c152829f0a420cec11184e3002610e2012c3591dee3c0a010cbb709be1284181802102e9004e5db833b1766016c2c280810052040c167400d976a00ac5dd8bb700262ecc00680f3004a12a41b18007177212b41e18503079100ae5dd80e501ba2edc00084a9002600445d9800d02ca0a8c14f86eb172e1ed45768173005a016c0148245005612a45d9800717720f0c286833d0102110c24380bc80572b7453f8a6904a60acc0138bb916b200ca013c3c301dd00965cb85248027004c0728bba802700340128bbb17662edc00085e5053e0a9400d801102ca1bac14b80e709520f64286842f09c6009c0158b59002500ae5dc81cd0736081c2208125026a092c2c4836500b6065c017833d012e0bdc0454027976e2ecc10783630296040a012cb9717660004012829f054a04ec5db804900be161401381d30bd60034543801b05461bac5dd81b317720adc15384b30081009614f82a517662edc00d800d02ca000401c802510ba2d6c5cb849f005612cc5dd8bb71766) (ReplayFast.packedGroup 4 0x3ebc7a486eb0a26001c001858f033e00ec01e83010a7a0aaa00bcbb3000a2eec5cb82a3002200045dc8b591e6637840bd800b01ba351c0ce804b1c520d440728d5b042e389416b843d00123dc41408fbf1f5e3d241528297053e1bac771804515d628a449f83ff03fe144c15583011dee163c01e819f09563bac0128eff09c209042998f5506e606c41bf801700322eca00bc017201a00da00cc01f00b2066c22840179e662ee47df8faf05d609fc2bc8f691e7a01ca00ac0050061003e032834680073d747af84050a8611840018042800f00443758bbb095a03745188bb9097e239c2a58086800b38c45da800707fa004400482811f7e3ebc006822300023d2415282a3053e1bac5dd8f7101ba03946a38d5b033a10f40df80d30016012c714844906a2005c6e681a909ae067c0b180191fc205040788b9715d63bdc1ab84c91766378400d800517ba101c01e805709563bb4210802509c2165c1b78f55088a0dcc80681b10b4a003c1bf8015099e0fbc0ab40198a72001a00bc3fd00a215fc5d9401397ba2e5c5da851907fa01440068223054a0a8c14b829f007e2354263803515ba10d40c38054800f001c0738bba801f2ed405285a50b4e08ba003c00700e2004c003832f054a0a8c14f804f001d004e2488bba801f01345da4007801e))) (q (q (ReplayFast.packedGroup 3 0xc2c7819f00361c7439a873704b20e8400f8aed15ea351c1408fbf1f5e24f40e285270076011c235803c803f041400f8b9711c611ac42e826702d202fc46e401f807a00ea00dcde102f62eec06e8d47033a012c71480e51ab6085c71282d717660014008801915da163c0cf8297054a00040048bb9002e000c0058351001a088c5ac8153003a07fc1a9833d14623f84799843d1ee20a047df8faf1e921bac180803d007500666f0817b177603746a3819d009638a40728d5b042e389416b800b06a200241528011001a088c5d9800500022ee45ac801702a60a5c00e81ff06a60cf45188fe11e6610f47b882811f7e) (ReplayFast.packedGroup 2 0x65dd801706a62ee45ac8bb3001a088c1528297053e0cf4000800f15da001a000cde102f62eec06e8d47033a012c71480e51ab6085c71282d700160d4400482a5002200341118bb3000a00045dc8b59002e054c14b801d03fe0d4c19e8a311fc23ccc21e8f7105023efc7d78f490dd600645768ae915c6)) (q (ReplayFast.packedGroup 1 0x2ecc5da8bb70001000e0ac82ae8003038c5da8bb3177600545d980051776003411182a3053e2ee45ac801702a60d4c00084b307b2090c009859501f5) (ReplayFast.packedGroup 0 0x22ecc0018bb48003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400600000404000a000000004000000008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400600000404000a000000004000000008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400600000404000a000000004000000008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 122, 157, 159, 174, 182, 205, 206, 218, 226, 229, 231, 235, 243] 0x808a40400600000404000a000000004000000008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

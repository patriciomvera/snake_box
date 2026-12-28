import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb5563234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x12223c46889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61b43584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11f88e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xf55e3258)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b435865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xea1cc32835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb956b236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13625c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xe3dc037e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x120890)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc31853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e88c)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6b056)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd159b244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1318b2)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3ac678af)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11b806)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12b826)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d61b43582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc758730c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdcdb2362)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e2444788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe7dc838e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xcf597242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1161ef)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12581a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee39c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c8a8)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1288a0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcb58f240)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x130830)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb355f2bc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d18f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106605262)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde19c2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x112a23)) (.fork (leaf 0x1a224447889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d53a8)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc6d8623e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbf57723a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12d82a)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e18d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe75c738c)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xce595242)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba56d236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf25dd256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x101153) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf83ee)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b736c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb255d2b8)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd1d9c336)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10a177) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca31452865)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x12e25449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc8589310)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x10317b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdd5b3364)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10815f) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1298a2)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x122894)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf45e1258)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe65c5250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x103145) (leaf 0x121812)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4561234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x11218f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x107607262)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee19c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61b43582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2dc578a7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61dc39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11d88a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x16e27c4b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815d) (leaf 0xf5de4258)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe75c7250)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e43b839) (leaf 0x142854))) (.fork (.fork (leaf 0x10714b) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de39c71867)) (.fork (leaf 0x1021c436831) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb9d6c236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf1ddc256)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xffdf825e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdf5b724c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758cf)) (.fork (leaf 0xea1942a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105603262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea39452865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb7d68236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22c448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x104151) (leaf 0xe35bf24e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x102a03) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1cc29833) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x122814)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x103e00260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778ed)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19a2444688b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe5dc4250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1d439855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x102145) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11a804)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x106e06262)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a224446889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61ec3b873) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10f18d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe7dc8250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xced96242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff260)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1101ef)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1de39c63867)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102159) (leaf 0x12c828)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15626c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10c153) (leaf 0x128820)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcad8e240)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1005f93f0)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f2fc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfb5ef25c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeb5cf252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107147) (leaf 0xd259d338)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04406)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd7da8248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8d6a236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x13625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac3184b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x120810)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f725e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x104a07) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12689c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe95cb252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x20238440861)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf4de2258)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b43582d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c678c7)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe65c5388)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xea1cc32855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x105145) (leaf 0x121892)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b435863) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x11518f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x180438f86be85ff26a40df803f04a50a0657d827915f906c6300871f050106b64d481ad00d606c217ec8cf149e235217dc4cb13690be64da896f10da24c2027c1190376068a026c04f009a26a217bc419083604fa17ac3d907ae04ea179c7c90fa60502178c9b300da025c20642ef810a0322101cdb5116636da0ffc1ff13ba080a176c11b05110ba633189a8855f106c08d83f4809f013c2b889ac814b26a44d682af08fa0a4c19581ad014a01ac09f42759bf637f413a894f135d0b7e42489b085bb206c40b814085b727ec0d942d9916a22e44e042d1900226c2165c87110de04f2164c32f13590b1e5ef8bf4848f30a41238c2a85470eec15142c5935206dc4fe825285870a8407742c19bca053c6f342bf8782133a15ec2a501dd0aee4f280e885733444692414d9af605346be42a99c0e0aa215bc2a101d10ad650e84cc85630f0426342af935a11f4197415182a23842154c1511c1d0a5e14b89ae854f25ac4b089c08547137c267429f914626ca14bc37d142a0dfa14ac90911a10a4e4d4847d04a50a466da841d1b6d09d66fd84f51bf9054670581511c19088609c822104e906de0db89a883b307644d9428987e628541fa4287908620a2140c68b12e21ada13fc8e10c3a242446842798b5226c213ac68b04c509c626489b4812326c42d4809084db0fbc1fb8083083204fa134c9a9026a11dc0e6426392e61ada12fc135080d094e0d889a884a3251c4778994849f021413d80cc849b21d443b813c8497210442289c0849303c4079813e848b0d3c1a6813a848738b471e41d583aa322a11fc1d5191108f60ea8c8684770754642417782ee2e8a11cc177174108de0bb8b9e846b05dc5ce423382ee2e6a0c4c189172908b60c48b92844f06245c8422583122e3a111c1891719063e0c78b768433063c5ba4217831e2dca10ac18f16e108460c78b6e841f002c5b341a983522c52106c1a91625082e0d48b10841306a458740fd81fa2bca0cbc19715c508160cb8ae08333066456a418183322b4a0becac502fa060455b41e782fa2aca048c9a50121077e421881e83b7327464f81d98ec226c20eacc7f000232020e8c6c50d8e1b2436581410f961f3c4e041cd835a26a20e4c04b1359066e03d8072832721e443d813c831f2dac0a38b6c83132e245c581398c0626a409c8607136505fe5bc89f716f505de5cb814b173105565ac8b5713de2cba005cb1b0016062c0d48b5302aa2c1458a8b27001606a407e8b5302aa2d5459d8b3d165e2c8c58981c9160505565a18afb13ce2bf2005c1cd03a206a458b818b1612066c57c819715d2064c0bb817f0312063c0aa800b1c7638e453c400b80162a1a0aac1551529063e0c78a9e83130624556417f82fe2af20bbc1771599064e0c98ada83a32cac58d41cd8352062c07e8b3f16822cbc58d8b27162a2c1c0e4caf315d62784576417d82fa2a840a18aa282fb05f455241a996160524586418b81fa066c57b40fd835207240c5818102fa2b1c5648ac1156a2adc5588aa501fa2a8a0e4c19915ad06a60cb8ae48337066c0cc819315b1066e0cb8ae683332b3c0018ad0832f2b740a28ade832705dc0c58aca82ef05fc0bb8aba82ff06240bf8aaa8313063c0c48a9c831f063c0c98e391c6e29da0c9c00b1509063e0aa8a92831705dc0c08ab882ef05fc0bb8aa882ff06240bf8a9a831306240c58e371c6a29d20c5c00b150506260aa8a90830305dc0be8aa682ef05fc0bb8a9882ff05fc0c08e351c6629ca0c0c00b150105fe0aa8a8e82fb05dc54b817d02fe38c47178a6e82ff002c53e417d82aa2a2a0bbc17702fa38cc7188a7082fb002c53f4177951a05564d28a888017268453d4009801228bc0054153801228b40054151801228ac005414f801228a4005414d8012287c00540078012284c0054005800a2744003414b800a273c0034149800a27340034003800a272c00340018002272400141478002271c00141458002271400141438002270c0014141934e268c4de413f934a26844dd413d9346269c4dc413b934226944db41378016267c00441259242002a088c91f0015042e48d800a8213215400541078ee6001a082c58b000d040e2c480068203161c00340ff8b06001a07ec54f000503ee003854d00090386003854b0009037e00385470009037600385450009036600185410001035e001853d0001035600185390001031629880088187145400440c1892e002205fc30b000902f6184800481730c1c00240b7860a0012056c303000902ae180800481530bfc00240a785fa0012052c2fb0009028e17c800481430b24000409f858a000204ec2c10001026e15c8008812f0554002409382a60012047c1510009020e0a7800480f30534002407182960012037c149000901b60a3800480d70514002406982860012033c10900010196083800080c30414000405f815a001202ec0ab0009016e054800480b3029c00240578146001202ac0a10009014e04e800480a3026c002403d80da0002017c06b000100b6034800080570184002402980be0012013c05d0009009602c80048047015c002402180a2001200fc02f000100760028025000d006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d004600080150005003e000801300050036000800d0005) (q (ReplayFast.packedGroup 6 0x3392104c209044d11366178c42880b30bc62443338582306218bcc0318310c566018c1e85670acc5fa421184222f42189cbb717a10c2e1088bca86132edc5e5430786060ccc618430385820c5460d42c185820c2c60242c185660c245fb42b384660c0c5f04063802a005c0018249008203b418b8062846708441198bcc8337051400782450335084611182111771088613c82ad0441026615980988487123c189417d82fa10120f3c17d168e079c1838b5e844705f41118243169109d6160827487ff0b041ff43fb87f60ffa221cdb31b8511066d88dc2887f36cc6e0443d9b62370221dcd911b4110d66c88d9e8867357c11f44319a7a3542217cd3b1aa110ae69e8d4e885334ec6a744279a22349a211cceb1a01107e6768d00882733b4681441183b633520eacc4f03a9103e62881d4881b309c61d440b984a30ea204cc271879002e0058bec880f002c5f54405968e088a0bec40502fa2c82202cb1d166906a670a81a88473384c0d4422d9c2a386210cce131c31065e0cb8bd4840b065c5e9400b832e002c5eb4199840a2eea0cbc405043208e41168199032e2e12202c205177d10061028bbc8353385c0d441519c12054213acdf904e90ffe6fb8274869737d41a543fd9be60d2a160cdcf05810fee6e682c0860b372c18242df9b920c12140cdc7050108fe6b6823e847b35ac11e414d9ad2053416f8d74829b05346c041db9936076a11bcc99046d08d664b8234844f324c11341d598c20752112cc5f0449085662e8214841331641044333982e0c56600830b97e60c265ee8303979208ce1088bb484472d740f34211860e0c0c119822316fa2d6c108430386062ea2183cb4504872c74598418195620602106caaf030106a612181a9041a388a0d4c1a91c55090e1218307041a3882183c1a91c510b061608de3060e3762160c2c11bd90c161828de1060e375a182c2c11bd50a061408ddf060e3752140c2c11bd108fe11f82df1af108fe0a68d84847b08f416f8d76847b05346c1423b84760b7c6b9423b829a35fa0edc23b047a076c654423d861232da11dccb9198508de11b823b03b6329a11dc309196908de65c8cc0846b08d411b81db194908de1848cb2846b32e465f4227844e08d40ed8ca2846b0c246584227997232f20eac1d5044e0ccc6374227861631f2112c23f044a0ccc6364225861631ea10ac23d042a0ccc6354215861631e2104c23b04120ccc6344209861631da102c205046e06645c08226840b0c0c5d641e783ce08d4112821516fd079e1818baa830308241408305040a06040f3831487530ea44d6885113610fce47088d087d71c9437a410d828e0efc08a810c80e70514058808d00e50afe4da84df057d0bb620d82ec87d3051c0b681310219055e0a5841b025606ec08d815685770aec07640af829202ba1f3c4c513690f9626789b487c7101c4d94007800e1cc21f0c66713510de61bc89ae87bf000439b43d9913e26ca1e6c8a713650f1645089b2876f22944d943b582a614ca166c00105990ece3d989ac8763051c086437786ee26ba1bdc37b135d0df61be89ae87030e044d7437f86fe26ba1d7c14b0c2d0eb60a280728063050c01841b3836626a21d5c40913650e8e20889b28743103c4d9439f881a26ca1cbc14b02ad06be0d789a8872b000c031438b828e176a196c32d13590e160a98994866b0cd44d6432b865626b21c1c7fd13610dd649b89b4801300244cd4373926226d21b8c93913690dbe49a89b486db24cc4da436b898e26d210bc1450b25082e00485348333085c0cc8b6116b203e45ab419986d6082c58d8199166a2c741048281060a08140c0831503ce2abc4ea8ab086d7082c5978b3303322c6a0ebc1d706d30a7413b43679a7e0b746a043658dee293437d4363861a0c3c09d435f935205bc09781cc838b07140d7435b97b219a45ed4355878a04ea1a9c90111990c5618a8ac284eb09d4700434b84ea37fa105c20b16990c161828aee85030a0457f43498cca26a21a3cddb1bba0cec24389b28677376c4818ddc867330a43668c2a866f34fc4098d40866731941568c62866330dc6148c2b14210cbe67787bf19e10c9e06489e9018d0c9638386f6864704d4207406580ca01840e641b5836a26a2190c2ad0e3e26a4242804b03990c6e098871f13510c664a3894113810ba623e815f08b50ab61568729135107e60fc81f70275083e4d4860105d1063e1c68813135d062e19889ac831318dc31c813c82ff102c4d94177882e0a2207eccef068e33c2005c17f063205dc0c48197170e063c0058b1b01fa2c8c1078155166d002e107815503162cec5a8800b16d10c661818bb082ff2f0c5e0831902fe2eca18cc197170608b411c821986062eba0cbc2190632082c5a8819703162cf218ccb6504162d2c5a18b6316b227c45ab420b832e2ce458d819982fa2c7a0cbc17d01fa2c920bec20b06320c6c0cb8199062a05f218dc30515e10c661408b00862b2afc0268ac0861731c40038c72861332ac0028cac85bf35c416f8d6e860f37444718dd284eb09d46fe84e31bf509d613a89b4841b38740a98e1e835338940048e26831703f459481a90502062c58240fd841a0c1c18280fc860f0a04581430595d6021c5764303974a18ec5d341db93620c0c64f8c9d03b60bac4d94303935a32743af8c9e8603) (ReplayFast.packedGroup 6 0x26ba06bc0d701aa0592128c31b026209444d440a590762082010c021135e20c4410402b935202944d689a9008611f4164802b0525010602082ba82cb1c1c25286f682471a0c4a6893a82271a2c4b8893a804b000c0a040218042112c23180850a4e127c25a84bb00ce044c01289a908fa26b40ef89b08227044c1d8406b8eb20f7a012c68306ca156438680248043118c0428527093e12d425d84b9004211540354107935206cc4eb81b480d726c4035806702261a0c1d881230aa612b42ac82ad05fd01ae410883b10620de4056811300ce1a0c1d88551004a01ac1fa89d300de041c09f406782260a140fe402180ce156c0b289b10d06008403583248043207c0ef89ad0752059437d836500420ab405289a88ab7044c14281fc8a9720e4410432582260ec2052c04b0149008600a816503be1bec1b281070a9626b415680210525019e31280670d060c92033c0670e26045c0fe454b8056152a2acc6830e0e0d92033c6250dee1a2a012c06700c20092035c06700c2155c383870d004b00940d1806b0aa5155e14581fc8a9f0ab434584ac8a97207c1d48843135a0b242a580410a9d155641d883106f1093609e824d0eb20f7a2a9c061027e26c405680bf0aa20fc2091c123135211c22a8c13912961a0c4b9893b10b626cc18d81330262098c4d485a504a211ca2a7c0a7027d153615281cc8a9726b40c589d90669152638f82508a8f216c4b7893a88e31c7c238410786ca1bec4d482ad037e068403081b480a703a402980e482031e4408081070281074e4b8837283972f645ed81cb03a604fa26bc19d00e2067a158c839104501e60fe8079040103d607a80f7137d016e4da84df0561015e02d805703f50e761ce882885d71d7c17589ac88f703e4111443389ca0de220ac83b075220a20ccc9a9025606ec0d9412182422f1c4d48bb30a1a06645e78be286770cec23d44018676135a1a3c415086508ee1a3841504750a0619d8280829b10540a6430782421002104c3e1041108d61f08234830304840c08307189108de1f0823688230f842084205824208122a2c121033108460c081210421065e0908196866704840c08332860704840c0830286170604090830a8a870604090830718850ace0908181056508ce09081810465088e090818104450556090818102a90b0609081810582307a1fdc33b07f509d619d827487ff0cec1ff430586760c1216fc33b05bd10ee1a3843a886b0d1c21a423d882a08f211fc4151ac208fa2a0c3471b190b5e1a38d8e82f71d2c16b89ae82e304fc17b82d507e100960ce8025034505b60b68171027505e60bc817b027514fe06789d3019914f623b8131039914ee0d78a03036d14e6614825b185514de4d7808509e60dda29ac9b50d1625cc1b9453396b217545ab453190622082282c4f30a09147e6718cc51999136667d8cc5089d11d60a883fd055211d220bc6b914a21ada203c8db11a9002e0908407001614345e2400b840a002a1a3cd8707aa3622090cb7902422dea19dc347135a0cec4d98ddd09b2147a1f0c3e1082e26ba23ace1b035103260b4847508b502ee05d827d006a0322297c35b17651226244847711a114b64b8886d127503e65ac80f916ad149620d841905ee092401980ca808f011c292452b90c224ea294c97313060f92292c0350061140e46d85028a3f24244d4451991960dca28bc2d305ce0b3219ec33d027d117622e89be8a2b36f46df82911b4636a2282c0850a0913b66d48db8841b04e435f41e782560e820bec4ed076905560be815503cd060610680390301144e6668ce28a232f643398bda8a1f056c2854023819a008c064450d97b2070c5ed450b827e120401b81a489bb13744d6417f936605fc50b83a08a13365c6d4450391c6140a07fc0ff1351141e5ff8c068a0b047c0fe4503823e0fd227fc489135107be0f681ef027513ee0f081e3027513d604580ae89e300fc0d7447b93663694148843d1b5a36f426b4417991a0b5c64744159ac611ec6b243e1991a1d2c647420f882e105207fc6011202083c07f83e089d71b1427541258d8e04921c5c38b027913be15080e489d71b2c4e044e99a6e352a03ac0750759139e6a58d5a89c7169409e44dd8eba23fc1d9418f831e04fa26ccddb0912377226bc3fb05be05441fe8219055208e220ac415137d134e364814089a3301c60e44cf8d92168435e44cd8bea1b1c35f41018f1204043c844cb89ca0daa264c46305d1087610d821d039904962fc86be8223044409288d0898f236446a44c58e0e12ce30c87008787137c1e141a5833e27d40d244ad8dea292437d44ab8c5a18a409e44a982ca04ea252c6230c3e04f2250c03505dd0f5643e89b507aa21cc4d9449d8226126e09883b089331c1c3128700892f1b0452386bc892b13d426f836e8927009401380ce85b726a416d8252878713d41b6435587860d52177c28505dd0a8e15189b4892307d40f9813a851f09f414786fa891f04bc1d8448387a60f4409d4481837606fc09f447f810a0de214dc29b04fa056c13b447b873a20fc4d74479810a26ba239c86910d604f2238c6190e0e1bf2128c62d0de9054e41b81530e2a0942065c0d113be032a237c081019911b66ca8da68477362c6b3823a88d7350c6aa445f9a3234d222ccd191a5d114667a8d08889f332466f42279992))) (q (q (ReplayFast.packedGroup 6 0x171e31785c68c070ce461945ff85ee17f61fb89f507e109de15082768bf3099437a45f7859623322f9c14b01f907ce0ac81f28be30a940724437886e0fda0cfc1bd033d17be11b8dac8bbb2ecc4d48bc70a1a177218bcce30bbd091e18b8247186517b64188820872f095c1cb45eb989608922f4c6770e121bea2f2cbe30b7d178e4688a67119917860b183e08bbf33e42e145dd86120b1a2edc1e903d604ea2a9c5cd1b6d0ebe2fc88b10bd61b1c1d7434b887a34dc2a942a9858e3022140c28106960aa22ecccf90b86347226cc4d90b850a9e153893a862f302418b45538aa610022c5c68d03ca1c7c2c545d38aa237c42e945d7842a302462383179826159460e83168bab311c10a43ad858e302460e407780ee0eb22e9cdad1b7a174616f84748b9f030c4df440790b2101a2e6c437087204fa0cfc283033d123e14c80e883e707cc24741d7816a09ec0eb4451889e11422e5c7270011172631286830ded171e38f87008b8b189437b45b7860a11d226cccdb199e338c26c4031806600c22d8c8b71176270219ec9b31b4636a419e43fd87fa0aa2119c5b1163608ca19dc5b7067510062db840088a334142284181963616c40c044279a0a109a15ccd050571084658d821086672c6c2d8833286072c6c2d8830286172c6c1854543963616c42a142b3963616c4159415596360552163c5b1058d0b062d88b1b0581002e2d8800b17fa30420a8c5b702a10aa62db82a88b87341468645c18b622fea2dfc5b117f116f66828d0e806300ec01843e5936a0f94506836a89a71b1c26943b1822a0ec22ddc11f09c20fba23ac5b707fe11d22b3c24718250c5e61a8bff062d10162d88b1b061614341634127880a085202ec8db10c2233a014c05d0052159a087c127021e0ec22dcc11f03f911ae66c846b19b516de70184ff1c090cc661183308b6b04e427f889b02fd099e15682670df50f0e26f89b509ee0f0c536836e8b6718d40b089a8891f045424745b197de1a345f84027804e04fa254c5511b590d4e317835282d705ac254444d889a082223dc29d02d209f405a852704ed0f7e1ef813c84472c6c111847a8b5f153c67345ad801a04ea299c67f0d0204f2111c22302aa14cc5a143b7853e298c1db45ab827e0b5413645a981e616722d1c0290b39167e341836489b708546198c46870304541f7405986f201641c043e18266043210ac3e1042908261f08208844b0f84112440f87c2103a0eac3e103a90fb6279811f07da28841f744d589aa136c0e043b589b60ed22cec0370195166e11782290399166602584ee8a0f30dc19883390a0d07f627981fc8b2f2f6433a8bda8b2b20c4414446d8cee11c219ecdb91b76080c6c9846c804b36d46db88bf004903f66778cf101fa0cf2002c0050281164e04183f68b23210c4134335811615ea0c5c9ad066a27640c542f399de0bcc678458f935a1214025832a8b1b19f4296425f9366121412f43e198aa0a2c629419787c2065c2468bce832f065c5f3448d97b22f6c5e38a07178900966da80251b6d121e2468487135a23fc4d9458b8c5e1bd22c4c085050a07f42c3ca0903f51616418883b089602b41bc42e385c60b3212fc9b30a02097a265c8591202236c46b443b936a0914265404782d6011a006c41d001907060e081bd137d103646a8a4b119910265d9831317c62f942868bc5061107660ec89b087d302140fe4347881a10246148c2b1842284460942d784f6079413b4117822e0fa211fc34705ad08d611f82d6842b085411a4205840a2f9a1f0c19717d10b5e16b843a846f0b5c6ce41db846e0f840ed8cd68b0708dc669454f846e3342246c4871366240424689a889ff26c44c14487890e26b448984fe87c7006c1f1453d81e61074067447f935e13cc23f449d8542153a023c0b3008d11560b7853c877b0ef428b432382b212720cdc9b30a020c8a006c00d0335009621c8024879f0f3c22a453b8a7626a210bc67b0b2a167c10b4313860e0c4a075c08b01d50dc64b783708b0325cc1b7423d9ab608f22bfc75301fe05022bec3c7079204ea076c0eb13ae03b221ac34708690d1610189b286830d041a289be846708cc15982c70a1a2f121c9c39313620cdc4d7457b81d6276407745419a8e05362a08d57029915e62ba86f48aef20c441042b780960ada2bac6890d0e04f21c9cd3f072635022b9c81f108626c22b8c6f914ae1bda273cd3709ce08f21a2ccef068a33c21a0ccf119de0d042b7c32f135911ae6778a1b19e10d163df8345135908ee235823a8adb1bec1b282ad0e4226a402580e68ad726a40b984b48ad31af452186ba825b26cc20d812d02fd059e0b181670275159e05c813e8acb304c19c8c1d186513d62798085040d11ee597847a834f00dc0df81a687c7092427a43a187c602a41d045638b4a1a4413145618b4a085a230c31b06411176230845c866330e41988c1318391576423881e8ab70ea440f42eb84fa067a0ecc2eb03b11566065841d816202cc09d4025883a10dc4d9813f117a00922a9cd4b1b7a356c6d6823d0aa30b5c6cd44b588fa07321c2c70b11d20e1223cc83108f2112a252c9af05aa059224dc0e513d2039a22ac16f0935112e41d883106f9071e0e3820e864b1a2c164c973127505964d7838113be0dea010c021093e12e40b280850a6202941be41658a62) (ReplayFast.packedGroup 6 0x8409f841d0b39003e2e8800f016201d403d800d00e609e40d889b302fe0bdc01b80f30b3a14f414181138732083a076c6830c5e0faa074c02101ed010640f847d0112149c341864f09760ea44d88843108e012c051804112de03a429389b10082211c4228841075212e424f851b0a420084436896f00961a0c0898123135e020432880a506320df40a78055070e0e3c076849a81d310744368123127626bc0748279001a03de1b1862281d31a0c07482ad054a1af434d86fa81d3057c19a80e900a606c412481290c5103b614c89be808302244d8884308fa0ea4423804b0146057c32784a70976149c51389b303ce12ec04489b11256210c23e83a9108e012c0518a270a4e129c25c828702be193c28d8521008226cc42383a902be193c25384bb0a3614845138577104226bc41d8645009611f41b1841d00f603dc29f4041808e01044d9815f0976289c3224041827610740208075090203dc34180ed01d209e415682210dea105c326810683cf079c322841c83cf012c23e868300820b244b980ab0c7a092415680ed04f21af434d86fa81ef03dc0f3428790722082044c8210cae208414389ad0c3a022232bc831135d187641d84b9093e20c41bc805900f61872044c287135a208441d864f0972127c418837900b201ec010862280eb022403a465588c60e02239c94b08e624ea143c65510620a1c4d84655936212e424f89af050e20ec04283788ca70ab414745479296151a2f3c5a50c02158434c86c287171a0c09e84730bce0e2a328c7030e361bea327c531135e021429884b9093e193c16989ae8c9f0de441d8820858f26a40af847d058d192e1428037064d18fe31f89b486bf26a423e804b06bd05f61cd817c83a329ac467406f80de1f140e84619860e26a45e38bcf0c310dee6038c230a0d0146028805506f51926231811f0902057c0d0464582620ec2301c9b30256041c049839e824f088c1838bcf0bca30241608603024d190e4da84e107760daa170c2e11b6917c604685f08c8309e4073459185aa12022b3cb4301f20c2a0e9c9b50d16074a26bc68b06e506960d284d7004d11d6025849d0ab603a2181c9b512de0dca163c1bf00860b6a0bec46902f9091e4d888390b2106066d28d991b5236fc23a40119b4a00444d9412784460c1c5e785e506120b1c1238bff060606042b3812680df13ac3e381d0808326cc025847d026a0aec02082a5033614041d080f1093601bc09f463f8a0209c231ec9b300a603a407982490c770bdc17283a280df02340b7806e8c6b047420d83f08c67092409f80890af5187e03783f100e201a40dc45938b260fba03bc077027501be049806f037101de2ed841d00ed13be277861e8c0b012c15b860501d118c60ec87a306550966156825883cf079c124462d83ba304a21dc2b9085110862ed843a83cf26cc21081e68c5704a409f462982be12040dc4623808e04ea1afc2a506bd11561458622876f04e41db41b38262115404d81b28b0326d434585808c47161c2ab4083810607ea310c2ad0af5187e30280e48c3b00841b14269854a09a223ac47509da0c1230dc847103d13b64d98da5052213b20b7c17502dd10960378093020d096609c86550399095612c8255027d10862108425091d0c8e0f483228c3314342f246178e361bf2307c12b0371034635c86bb14ad01fe03f80d08a671c1c29986f6866b06b430742d78a4e02d416b424181e20cd2055c2411365028e05180ab06590906095841b02fd07fe12081fe8c2b028c055818a82df05bc09d41ff823a07fa16bc17305420b5a2fbc861064903ae07880ea844b30cc11245e9831217da1e6c15504462d0c2f48b2e853f0f34523829e8b2b153c2ca46138b4e1af22fac0150026005c285444d99fa109a104c20906660ce4226414981fa05241794009908a25ec39580088353118c08f84f307f105460a881a88be707e413b44ab8e3e19dc2554277816a09da266c58319cd07d62f982f280e707d403943b5851a0ed2255c5f50d8e13321c5c4ab071508e651d86c08433086411c45d18d061c241b244cd8d8228ec26645658aca17522e1ca2506d509de13e815b04ed16f60aa83088b2b339c295ccfd0b81113e6948458840313940428200844f3314113431590861652123cbff180e0c5412344119a72352a207cbd9039e2f6a113c2270bbe170c1978cdb089d08265ff8303089a159c10443bf8506083a0f0c9730a55004611b8dad052236f422185d0801b003c008800c822f0efc0f0811683b7103c0ed41d583aa076a116c40f082105460a8822c8433054410c44278b7a109a308c5bd1a4517062de8d20840b08142e04197832e1702112cc4d044916fe5f285be88f707c423d43e380320f8a0f9c3c903e50ede1db89b288ab11544d44395806e03cc0df803f07290da60f88368891f03d424789be8b6318bc305404181e60102170c5b11b6d0b3617082cc8c1f09240744543851609f437b4077811201da0aec15d02b204ea104c5430411154e2a98db4834725f438f81a28c1b1c7c33b87008b9725dc2e5460b8e3e19dc37a46099866049a1a5cd291a650856694834a8303060410a44dd90861372303c843103d068e30084168343068c4e981a0824304842df4409881216fa2e1ccfb0b8517a639085e88c0b0ab437e433b8aa20cea1b4c16706d1)) (q (ReplayFast.packedGroup 6 0x2d0c07c82108b93304c005840b068e0ce45ff8c0a89cf04c4086433b9b2610ac21a84e70675169e41c88208b231c1c2e4414793520ab409c814686570cac4d6420b8caa03da033c08509ca019a0f4c2ab074e082a033c1e900cd034e02585f0808301041428119027e0924069410b8e36042a2bbc8e3077d0e0608a8159070216440d0445d85320aac22e43558f1a1e2c0bd855482d705ac1aa403b827e092401d82ba8ab302d414e8240828b26a4242813504be0a94025814489e326a415284f088bf006c00c82490ab10e0e2d388470705113e68a845f089d153633b87030aed138628689a883fb02140fe41dd936a13841dd81dd0c7d097e4d4804b090a153206ac9b305ce097a049c0d901aa18bc04942dd85ba26c2149c04b05250f860af801d0032005423b803883df07bc1f0813a8c0f02d437a45dd91e2236446b456b9352012c2b545d7828a07322c5c21f198a153a069c03701a514ee4b9861285f726a45e2835b0c0509c617d8a2704e112d60af84b4825304a44d444cb8c5e132a1efc75907bd0b6e16d818e883f14ec69f441993660b9420c828688270ea440f432387a60c8a1cbc1bb02320e5a10fc413083e11ac673421b986e18b461040e58436087c072432b809611f4195430984460c221bfc487120224241d089ad09020faa158c9af01020e1c1cc837e8243162c09085d70bba05541118b43165e26c442382b08a9b26a409a854c8c072f3c2f245e78bd6079461f45d783ca077461f85d683ff13cc0ff44b38e3e12ca2eac72309d5174600d801d002e137c1f845cb90da0d4a1e2c9b3078a29ac1ec45c3921223422dbc9090bc516766108c36862f26b466c832f062d161e4da81f106ad15e611080388aef1c6c3804129825206ec0da437186e226d22b1c9ad05ce163a0a0c14109a61684361453d9352012c245c9a9026212140e64357936a140415a42cf8aea171a166c2cf0599082e245820a813302641ab430391b6053a0bac3d5060605d21b6c36d136914ee0578d408a6723fc46645059282258c1b744c791c2131a21bc6071361010e4d481bf0085004611e814d046a004208dc4df0b9a10dc144811b027d10de16a843685d704fc240803705d509a618189b282eb0ee44d94045935205d40228268834b004c00b8037034a1672176c2ed0976135e00d800e81271c7c2bc402b805626b2013c093004d132638385c6836b26a40da89db036d131e312814e853f0a7c4d9436d90c20db21b3c3670006063a1d8c1f70761130641784ea86db252c1b640bb8176091225dc2ed04a112e627b84df0b01129e27f8494893f26d40fc840885d30d8c174435582760d541d84479936a137c1dd863e880326cc28083bb025903b668e8d39086210d421e80ed080111ce346847286e325bc1b88a5506e5113e2278d4888e713041b9446f855a0a840c544178d1a1a0c1f34409936a170c17d43f18776094609f82f704a10fae152804b03710fa623182ec801f0924007813e87cf0a1428243bf823606ec0d043b58d16171a102c20517b2065c2a28bb3140a2f6a100c41b040106760ce89a88567180c4d4409b8566026a0d9c1b3135109a613489a880d72174035438b87360ed21bac90d0b950ad64da82b507cd01ce1a7807280eb02c403a417d851a05f211cc2390d7d0c3e1d48630808f0c3c023418f831e34fa060c0c10c310dc61b889b486cb007400c81ca869323c4263433b9b260cea19ec48103410c6617b819a854f0c64153431b89ae26d2171c6250a650b6e0a58366859305ec2fe428793660e8c4ff839e840310641248201051a0efa131c00d07821322129cda31b320cf46d48dbf0b6d094616a85fc849b047c27985870b7106a61dc813f05ee0b540d4418f9a820e4c0c740438086094a110c9a905420bfa100c59d08de0bda0f3c3b9041e0a220e8c0f108dd073e16782e283930b4c1f84123824626ca0cec2db036a010c315418b8df2294c37a414f83a223420a3c259028b28040d7413383be0722093c9b50b0229a429a407380f601ca024c13b02da01240dc412385ca097a085c4eb0cee125a076cdbd1b5a154411e80e986963532073c4f709ca0dd2061c8db05f903062f2835b081101be03781fb011e01b429d40b983ca139403c40af902a20644e0406b8e8201aa053c9b30c7604fa04dc1270ba90146169805081130a94120406f80d201c429d4061935204fc240806d020d013630a81650172029c0c5400d809a12ec24f800d0a960a140428079040212e441084790b0a017c091404d935e14c2020c28507d1003600689b0807326a4240813f0256041a006c00d135a077a010c1bb09020924007c0810a7d0036044817b0a4e1a0c32784b9093e12ec28d8521144e01044d489b101da14c44d7800f02720034327807b010203a2006c00d02721a0c4a58973127621a401086830a8e26cc09c831b026609442b18472804303dc0a2854907150036231800d02d603dc0a3802100c225cc1fa803907c226cc34185490e3e0d942f3824c807303c44d4817b0d0611b438f81a1082e1afc06082790d9a02bc0618387137e207c141809b039e0d942ad8841108a0674073870b00de00e402684eb0f1a042c1a4400f8a6226bc5138527008226a432784b9094e12ec28d8521001e05ac1d880f6801b003403982790e3e098a091c2490c9e) (ReplayFast.packedGroup 6 0x20c4410409d813a051402589b3080e0c0c24381610c36207c1d4849b0b3502764d6861c812f0e94158809d065501ae0c8818d018d008600889b1136605144d68843103d004624189b10096008403580d70bda120c4d984851362169c02581270022056c05a82a1044218c42458821107602ec00740119a2a26c401085a7165e0c1c2868bc7179e179425a86150cee07846f883bd01f2304c61f83cd0bd6162c15c809717660c2415485650c362d0c1048cc51a2a371466d86571aa6004206bc9af0bd901ae33b8385080e0c0c035848711e223f40c4866d1082207a05dc83b010a139405d85848023345466d84d91a3a34e407484310022113c228867305b634a469940978e0e1712010c3bd0906012c33b89b1024e057c23e80470042080c2a3806b12fa096404b82f30b4e144441088311076035c05a82210c62119400783d7061a0d3416640d7965e0c1c2868bc7179e179425a86151a2a336c07c86771826354c4d88c3f079a101406b85eb08462d0c5d982b90412026c26c86570bf234e40748431047a08fc66280df9a2a37c40af8cdb08a2113c0a68237087e060402383e103520f2c22b830d01bd06a619181a7035106066d18dad0c7a094c1b3823b1a52116206fc3230841025e0af83af024a070c03bc2ad05250086241804702be012c4d8812713660f2c2d3851100ee149c2b5846504ee208404b830d039e20ec01040779362169c59783070a1a2f1c5e785e5096a185461f85eb077a336c07c8677080a2d0c1858565099a0f342c581e11be2120c0938c131aa619bc17f80770cee1c1c2e240779766129c26c82bd0bda345468e8d3901d210c411e823f198a34540d389b307c2336c0c78d291b4a26cc023847d02be34cc6a3814d046e36b422181810476116422880df0646091433080768a2326bc2f643bd936218720d4c1a9048a0ef403b4483936226b430e4045936601141af80730905129e07c8b4304120b5c61f44839366120c06a813a81bf037c33844658a4e17ca202c847103d0b6e2278d4708a2037416d41f783ee10121f5cc13067217c21eec15d07d503b64d6832f19b216bc2268da50522364c6f88ccd062e0af407683371a520cea053c9b30b56129c05343db998a26b466c832f0b290e2e232838a800b14442cb8004867b0f741ed833c857b160c15e85c88ce319cc01c43d38e3e0c0434e86fc821f0f4c08742958c5e0a5230bccd9135a133433840fd8d321af207dc7030c2d037e00e801b01f9037606e80df05e5038607080fb05e519ce009801501f919c6197852a86db26d4341836c8cdf33146664005800a072a0f2c2a90aca079461f426f8d1a09bc2e24653935e070426a848101020e3c1be4385906e0e1210dc4b50436179a309c3350ca6003a238c12b0c250086132826f00420b12185c2a904660c2c5d98471178d137626e89ac8cdb25f42d284eb028d096633b85a10d920962171c41d001d001e381871b0d8a001a10acdf10429035e06b82e28ca7194c2d4412592fa0492335c4eb047108c60ad8161031508ae115823108e50a6e0f880b5053519a634189b48a8f1a0c2a34667817e17f2332c6c90b420342331c5df0b91198618683bc8cbb02d437b465b8156029a0eec1dd06f507864a581e08caf133428f454f999a11ae2a7846a81db345407645d59366134c35986b10baa22d41e24655816a30fa327c0b50b8919362be83f68b6720ec414445387aa16cc22988cc8c8b238c46845c191c6118c17e451f8a3e170231fc4fd09f226fa03fc0f100fd09a61ea83b904d110ce0428432807702cc01d463d88c60efa31bc637119d18ee1d4881e86f718545ff837a856f02d415b44c9999a13220d3c285023e118c0af81a68bf334744188d14875726cc1d58a25073d025e0988245024e26c2041c0970105051e35e8569028e1aea2b7c5eb0bce09dc61f40fd81fa15ba17fc44d057a109a106c9a905fe06fc156820d020d0bee11182fb176513865e284e088d714ac2e082bd88d6338a046c08d0096092405882bc8baf149c1e0845a891b121c48489a9054a04d401f822884b31af412c80d0845f1a3415685f88447088c2f285bf091a0c22114c5d7135106de114822f036d18c64d4804b054206b2316c82f105515ae4d482a10ad5161e4da85270b0d1876421881e8c331c7c35b461388ee18a2308c68b0de917c660e82248b7b18bc37a415582aa17942df848d0b7913863118bcf0b7e0bec5d985bc86b708cc1548bb306b61382108c6230421170667f85c08b9333fc308442799fe109a2c1ccfd0c21087e2c1821e8a9f160c67444e78a9e087a264c54f19d108161028c0c801708140054197832e302a25ac19718190c4e0cb800a846708cc604422384460c4a183c223060d05560aa831285d7056c17541ef8cee13220b3c16703dd0e0e1c189b088e712d44d44293852626a21c2c95907090ec61e483b083a7074c4da440582b2139a1f0c3e1135109c613889b483ab0f5423940c1987e088c1838197168617c407c80c10c26075433b85eb0c3a101411984711765141e2438401014d10165e389a9168603e420243cd987e2f1c1028c130b920f340ea86190a0d18ae47088ce8a0f141c2f545b78c5e16da311c155060d18766068c090661185660983390b39184e0058c0d068d074e43681d28a0f303461085068be3)))) (q (q (ReplayFast.packedGroup 6 0x3140d3813e81af086c4da40ab809626cc23b83c10156164c27c844908ba187a062c01113660f041f4401f936226b442185b3003d02be2d4819507dd007e00289af0b4e007c16a803b0492021433b87070c9e14fa01dc011136626d41e083e9135d007e10d89b4800b00144d88847103d00162638004800f1894327832b01dd001600382a5136a26cc2808135135e0eec312870711c2169c244819b0742106c002803b01d6105400f4005936a26cc0038501026a0eec31288e109120e840cd841b049226bc002834d05ee00fc05781f3083902be15d8415136226bc4da80070b4e02bc4d983bb0c4a2384244819b05ee00fc20d8501026a0e8412482bb074e0e9410040af935a210c40f403b816a15c200fc013001d001e00387070cee193c312801f01e2104c302401f800e1c1c33b864f0c4a007c07986050752207a00fcb430c4603e44d885a7165e01ac25a861518260ce415489af002226d44d983bb000a19dc003801f198a08b466d804b090a34a41a6834f052236946e28d531a2a364c0c384ff094615bc27385af057200ec1ac82d51a7e072c2148435042a14ac28f81f504b205b461f830b0ac900ee00889b3135e26d426f83bb05ee17f200fc625000e004438386770c9e09fc00f80f30c0a0c7c1ca401f936612144d7833b1369001e4d68436800b26d44d983bb0c4a26bc26f870711c2169c4688489000a001c09a8479080207c415283e50246066c06a84910d1a09bc37e824105ee149401d865f09e203141d383a5038d001e31280050e0e19dc3278007003e03c420a8604803f001c3838625000a19dc327801f01e61054302401f8c4a238446880050e0e26d44d984890cee03a44d784df000e0e641cd864f0776061c27c84fd082a007a035c50d01ad007e0c384ff009626cc30284ef091e00a413c80db05ca100c03581c5027d001e0088707136a18944d988e109120014025867701d226bc26f864f01da007c02683bb1362001c04289ae800f0a5c1bc817b000e012c31289b311c21224187881e800f207c1d4860509de03cc1248279030e052c27f82d11036001c41b8100800f189447088d109be04fc0a582dd0abe0d540888103020a001c19d8907015d03b602589af010203c414b8055065615ea00fc7070cee193c00285a70c4a26bc00f819101020744078829704c203b20c8c0110e0e26d431289b311c21224002804b0cee193c46883bb135e207c1d4860509de03cc13c818709fe01ac19d4095887a08f42e9401f8e0e19dc32780050b4e26cc31289af136a137c204801f01020744078829704ba03b200fc9af136a137c4d983bb136214a420482a30e0e18944708489000a012c33b80e90c9e234440f83a90c0a13bc079827901b600b40488095048600a417384030622007c03581cc81db015431086fc805326cc17b832d073e04ac09f8029094903a64d8861c800b169c59789b3136a00441488da51686188c07c8dc51aa634544d78d93135a3364197827f178e159c10884b503ba0a6c662822d08460ae400284790bce0f6c076839301d103b62158435087a08fc0a8813705be36f4254823d1a5213a2002cd15135a0cbc66c80111686188c4d885a7165e03e413f8bc70ace084425a89b303ba0a6c662822d08460ae44d789b509be354c6e2800506b623843128489052236946c98d29198a34544d783eb07b60af421a843d047e054409b82df1b7a12a411e84e9056234fc6a083931a660e3468e8317199a159461f82730af1001625a829b136607744d6832f19b226d41dd840907ca179c69481db060606440768d3f1a820e4c0f2881b00090cf6182813686770eec26f85d100710cae16182ad0df90c8e6c982db0a2a0b7c09b821904ea0c6622082ff0522368a189c54105be365c28a43099b2e0b6a181ccd9135a0cbc2114211842216fa17fc551087d0b6e2a88dae858334e46a642bd9a6e10ba158cd371a990aa6189840a8017002c205429b86260d1a134cdef07f5094e6f783fc847f37c41fd423b9be20ffa09bcdf107f9042640f81091041042e09b810a846f0f7c09e409d813a26a207dc67701f5078633e81e084670f04134422388c6191210dc433135d08360e782c08407146c1c5416382c60ec20e7c2230465070e1d480ea83530d9c0c784ab0d8e08320c8cdf10672304c189840b136612d430a822d08460ae419d852b0b5e086c321418d987e26c44be8677182608245e3862f07a5062e3668146830f26cc242865a83030b5419e4159850a047c2ed84f4829b199c25240398072061c25d40e993660eec31288e107e61224246831881af08442f240d593660f4406a40bb8e061c2c20f409d82b204c4083406b8cb21862008c9b1070a004403580c306da169c265862f07aa26cc2f1865f0cb223d448388210462062c418882f107609f405a89af012e04d428081d106fd025e33b866a80d701ac265801080d701ac0258047136626c409383cb00221c7c33b828f012e02d415084650b4e1444410830d069a16a441d81cf03a211c400740978b620042035c9b1135a210c40f40218a4e0a6a008c01113620a9404e80bb02be004415289b10042151c4da807301ae0b1c094804706be0a4c1b180f705ea0914166813f0492020430e85a7104211f40af8831107601ac22d85210a36025c32940d7936226b430e40bb935e) (q (ReplayFast.packedGroup 6 0x10d468e843d1a660b0411e84a91b7a0b7c13a8151050213b46cb85411a82063c3fa818b02ad00de01380a4805f001c34186ab06dd00ae4d782d30ac625cc050849500b217fa013c021000e1a0c4d989af002200b40c384ff092a009c015402d8032135a015c04b13661214128801d033200bc317846e804f0bb44fa8183030a074419382f700f607240ae4007936600144d78011136a137c00384850cee009c0af84630406011c0158013072a00dc0df8381067e0d0c0cf82450c7e007c15f8271083a03dc290802d041e018c1d1402b936626bc00889b5000e19dc01383e908c6057c24285d1005602d415081f70bae18cc1b1402b935e26cc0088005000e19dc0138d2913620fa40c78bb30a8a2d0c0aa84b501f2169c59781cf0662354c1488da51a2a364c61f80c10bd600ac66d858b057210a421a843d0b6215145a18155096a03e459781cf066217ac66285af1aa626cc1488da50a1a364c5e38039054a057c09482c706be26d4023824500e60bd41b180f7059a04fc040804b08e60a4c23e822b043a084c15a827107c614841c384d48073026c609851f0cde08242748227047a34742548d331b7a150411d8d9702a213b419e402b9362210c40f4027800e012c00289af002226cc24289b50ba2137c2d38027016a056c13e82a103ee17d4017801901e218cc16180cb006a04ec1228050804f00145d985451686055425a80f9135e004400389b10b4e2cbc0e783311aa637144d98485136a143468a8d93187e03042f58027037e331427382b9005626c4421881e805734a4015813501aa01cc1ee4027800a2ecc2a28b4302aa12d407c8011000e26c42d38b2f039e0cc461f85eb0182354c6e289b3136a143468a8d93007226c442180271076208a013c9af0022001c2d389b3136a17446948027080203540f982e28073162c15c8d290056140406a81f3030e1074044402f8902183c09f402b99b615140aa84b5165e073c19885eb13660a446d285650cde195c67180951a3a073c2b28c1309b2177c10480dd01c22f1c26984ab0e3e0bcc0a480298472133c20d85b4804f00145d985451686055425a80f9135e004400389b10b4e2cbc0e78331187e17ac0608d531b8a012c4d98485136a137c1488da51a2a364c2b2821f0cde0ae423582bd086a10f411f8151026e0b7c6de84a9047a13a469f8d410726063c1c48391030e12ec0ab82f109fe13f423384690d9a0ca44df80f5028e0a643204021935a26c4421881e800f26c44d68843103d0016002861b13610016002800711c2054c341862510da177446b88fd0a9a042415340078042001401380b5000e03c423a4007800e00144d780110042009c4d884b90d0608cc38383b502e611f4318822104a226ca013c0050b2100864d681df1361001e00286830e0e131c31288e10c9e26cc31588d109120f542c8849d0932197c0038135004e012c12084750ab6097c20c81af01a60082013c9b103be26b2010c16d004e0b9c14340078c4a238446880050d0618ac24c865f093a0f5426389b309120044383864f136226bc25c8007135a012c23a855b01e603c424d802101e203cc4d9833b135d008601082e5007100862c78029005e02841a880990121001e0ef89b0800b26c430d8677136a001c002870700421712003c03b0e0e19dc40f83a9000e03c415b802b055a189437e402b8076207c1d48007009619dc383864f00a5001e33b8707000e0ab415086250df9001e4d789b5007e0d3c0038011136200ec025800508fa207c0228843075219dc1e084df0e0e126c13c81a300560d8c032864f088e0cd416a83ee807f19dc383803f055a0a8431286fc807f001c00889b10076012c002847d103e011442183a9136a0f044d784df093609e40d186770e0e193c01f8017066901160af8004807f26bc0f781ad027e0b54252804d017e111c1fb403b936226b430e40338a1a180a018c13702a1001e3128006803f0c3428b4007936626d400283c1135e001c2c3801f008a11b200fc9b1135a210c40f4007800e007c33b80f10e0e193c2098604803f26c44d68843103d001e00289b3135e26d4018804b003e0d341a7816f0cee11dc383864f0b4e00ec1ae836105aa0314124813f000e1814067849301c600cc0dc8131048900ee0028011135e26d426f8031003e0d341a783c1041500c64d889ad108626bc00f839d000a19dc38382470c9e00c41b082d50076092429f4031936a001416b80110cee1c1c3278005136a26bc00f834d069e05bc4d984770782137c23686fd055a01ac22b844504da0fbc01f803100ca0912035c01113660a446d28d531b2626bc4da801f1a52345466c89ad065e091c59780c108460ae45a186231362001407c806b096a185461f85eb08da2f1c2b3835b0aca185c15e8435087a19dc38386fd0e4603ec4218829106e0d341a7816f08ee0f046628ccd062e347469982c1047a12a46de823b043204dc18284ed1b2e15046a0841f11e61eec1d981d90fee0acc0d440ab8aca0b5c61f4095857a34cc21a82c1012901ae03585a7165d007e33b87070c9e007c05580f101da18141d485b28157007c33b87070c9e00144d789b50b4e035c05582d5015e26cc00883c107d102be12484150c0902ae1cc80110cee1c1c32789b3136a0f0426f80ab08c602bc1f840d7800a26bc4da80d705aa) (ReplayFast.packedGroup 6 0x12f425882771a520634662866f044e153c00d400d935e0014001800d0302005a00dcd1d012a36d46db84390035005e410883b08fd003668a8005176615145a18155096a185407c89b10022001c00180210776169c59781cf07d60a6c0ed83d506a62f1c286820d0672304c1998609043e0ae41a48d5312fa368c6e28d9302c2056c00f84530a6603ec0a7818d11fa336c46f866f044e195c20f8d1d0856104421a823d0952110411f8151026e0b7c6de8db7004a224433240039362186c00180050022003400389b1002e118c0238027054a012c045855b0935009e013802f0041009e0068005002e057c008863d00060234023847d08c60a940258007135e26c4314850b027e04bc141828d072a03dc174833f06860b4c01084df048a148432685cf02c900864da868305f1006e15e84351a660b0411e84a90882025411f8db702a222fc09b83670625005e4d78011001a000c0258007136219dc27982f903e6009c00b801b05aa174401085fd048a173405f80bd0152050c2b980a50c760ddc1968087090e15842f482cb0eb20a7a013c003000e26c433b82f903e626bc279800d004e02040158088804f000c4d78007136219dc17c8073000a00440068027136219dc17c816102ba053c16988e30b75009e01385b10c5e09f42878577029d00ae059841d104209141698554804f1204152804b033a06dc094849b027e0c741ca40038006186c4d840038072001400689af0022118c0238007000619dc4d883c303a621b42968263040600bc4a389410ab6009c05285a7061a00dc009802d11e202c420e802b022a130c14483cf02d622dc1db4039800e000c33b800d10da14b41a489471282156c01bc6771362207c084824b0216194413c80b50b31007e4d886770a5a25044a3886d06920584118854d0e460a9c125862c800700140068011136a000c2318047003e00be4d784df003600841c08244803f34540028bb30a8a2d0c0aa84b50c2a03e44da8011001a000c4d7815f08fa26c42d38b2f039e0fac60983390552076c055821f057218f4003897d0cee06a46a9850d1b26208441d882f106e009c009802d016a19440c6866f08d610ac21a802f136a0044002800d0006354c6c989b102be18f4003897d0cee11f40d48d15176615145a18155096a185407c89af08c6169c59781cf07d6304c19c82a903b602ac10f82b90a1a004c410883b005a19bc235842b086a02d40c685b10162080c023804b052233141138d1d082208f400f8573048a045429e81b308c205dc15581250682037a00fc9af010211f4231815f00960a5c00f838701ee045429e81b30556079a017cda30ae6207c69484d9108a13a468e82e1047a34cc21e84a90a8236f46cb823b1b5205446dc833c805726bc040846302be012c02c829705a601541c7838701ee04540d081c1074e0aac24d402782be18f4231850b09020bac14785b100ed000e01589af002200344da84df104220ec00189b1000a26bc008800d00562ecc2a28b4302aa12d430a8c1306720aa407c85a7165e073c1f581db183a354c6e289b509be012c003850d1a2a364c00a8019077e154c471814f198a18bc2738bc70572207c19988430c12336c666854f19c600bc6d18027042e07d42ef8d1d1a520252001c00305aa17f405f85368007012c00389b10492000c0d185b104f202d41614003849200144d780111362208441b882f10762ecc2a28b4302aa12d430a8c1306720aa407c85a7165e073c1f581db183a354c6e289b50096001c4be86770a1a34546c98bc70666182410f82b900060d342b9881f1a52336c1d488450cae0adc15e8651031a10d417084d91a3a02546998da30582121411e8613035210742a08131021a365c25b8322800700144d885a70492208441b882f136a012c003897d0cee207c1d482b7000620ec4d784df002602040168059089602cc169805f02b1000e09f850b0902000c145828f0ada0ab413c82c5006e17543a984d2804f0efc471814f0c5e18e41658026806f034424b8139055a06d2017c485033100ae68a8005176615145a18155096a185407c80111362169c59781cf07d6304c19c82a903b6056c61f8565043e0ae4003850d031a333c2358161029e236446f80fb1aa6371433b8d930462208437b8723105e02ec17082270856347421a8411047a0bfc11f8151026e0b7c6de82db1b2e15046948d32804f0efc47188d50c6e121c11b8425059100864d782d5029900364d889ad1086207a003c9b10c3626cc4d8800707aa0eec29a40078b4e0014010800d136612140038683004e02d4015800d0042009c4d780a5016a02cc0df89b3090a16c404e841d048a0b4c10d402b8056001c34189b102c219744b9802e805717d414582670b3e010a013c00d135e0e5414285a2801b169c00389af002226cc0108485000a00dc231868313620fa405380f102be207c1d48843056e009c052802b083a04c408a810d034206f401c89af0102118c0068203098612bc0f481e7070e0a5a01cc3210dea14644b94027804e20ec41040378b4e00140088021000e1a0c4d88bb30a8a2d0c0aa84b501f234546c98b2f039e0cc401b80b50caa207c6a981df018217ac2c582b919b615140aa84b5039e0cc42f58dc5009626cc24282911b4a143469489730b622f1c0a2809b1826195c10482bd09b2))) (q (q (ReplayFast.packedGroup 6 0x2d4009800f09ee0dba009c01f0c910046042868b001e0044042847d002e012c345801d003213cc324849d0ab6126c13c801b036203940ff4011802213dc1b74011936604ac23e804b0d16007400c811d0c920ee420d849d00360e7c38f84b305ce12b40098557022e0024008401f8d16127400d871f0959006e03781ad0c4e00ba00bc68b000602143908013001e005c279811903f601b44d88003010a046443680e7010616241cb853a802f26cc09584850d16003c1c181d908360eac1cf83d506e5004e145827b0df5004613281e3009100260388008801f25cc4d8400d8e3e16f2005c9b307da00041f382d309f5002604781fa800f000400189a90b61001621d854f086a13a411e89b31b4a0a440064001800226bc4188820800326c40008011000226c40028003001209f44d980011362001434180b502ea169c05285a90026001a004c9a9003e18bc34180450b02251c40f854d0495001e01d84b907d20942000c9b1000a000c4d4800112de172c317847b0d060c04306869b0b1900064d880050aba02d400189a9136609f426f83bb0b4e000423d829d00e600fc2e8800b0bfa0b4c0b380350196001c12488e30802005a000c9b10002077c4d689b1000626a400289b30b4e003c004801f006e25cc38f827d016a16a41dd84df0d06050c0848821014a20dc00982ed012e13ac17b89f5027215a40bf81c902c609e425785ac800326c40028973000626a438f8683000203642d2856101fa0b3a000c9b3000a26c42d3800f006e000c4d48009003e25cc38f827d016a0eec26f868303260bf42e0832511be001c4a080cb103e092c01a88410d8a025c2b48025027209e4000816303f216b200bc2951359003e13e80b50b520eec26f8463014a0784176400b8b52207c0e182f6800f03cc07884ba800b26c430d8003135226c4003800b0c5e053c47180b5098e09f42d38065000a0d4c1ea89b509be003c13981a510421dfc26e8017136a137c13e806b0ba20abc2ac85a9027d005e00f85590236208441b882f00aa19dc38f860112fa13ac1e286c30ff6207a007c9b503e202d41b5834d069e0da2005c9b50a4e00140f8805b069e0d340bc81d6800f26d400281f1016a000c4d489b300c614042d3862f09be11e41dd8031069a0d3c130805102ce16a401a845f001612ec0038250801726cc1dd862f0a0216dc2f185071359001e09688e30b8626b2002c003135226c4002897d0cee0c0402a862f000e000c4d489b1000a12ac38f862f01fe00b40d185a10afe24044be867706021b1430080550086171c41083d90e1620bc16c4007803e053c46f84c1104100164d8861b1366010c69489b50776137c13e8cc500062f1419c8c13001626c42d38b2f00b2005c1bd822d135218bc38f8677016a2d0c07c85a9007208942738005000626a438f8677093100165d98007024218241998bdb06ca103c08f84f50d9a08e409c864702c6178c46880050ba2140c291851d0226003a003c4ab0cee1c7c4d989b50776009c66284c90036007c4d989b5077600243178da50e3e19dc2558cc51aa60e142db89ad19b617b401485130a9a345433185d90056107c02980068037364c4d989b507760a4426f862f1b4a354c00d851319b60c5448482231a2a0abc295836700f5009e1978029135900162d489b50ba2021426f811f040e09541dd817d056a001427e803500fe032c01380f480530374014404384fa169c00189a90e3e19dc05a846302d2131441081a5107601dc00982f702d2118c4da85270776137c0218047061a127c0fc8245021e045400782d507f101de2b989ac805303840a482f309a600a2035c847103d0196480840680c726d41e5858680732d0c2708bc51352159c01c852f075901660198204805713a4015833701010156422837480630eec1ab401b8cc6016401884351a2a10f419b8076800f08f469982350a82006c6c98006801b12a417f800c800f0c2418c8065000e0542006c06300d60032003c13700d6001c1488da30a1100c633185d900aa00ac01840819a2a176202acd2900a901ee21d84e9006310d411e8030803717bc220806502a204dc00d806a80ef13a4032823d00f60542018c4a905fe01dc035803080f712a4035813680670c1c0198016800f36fc00340779b7a08ea035cdbd000d01966e2823e80c737141344059889a0af202ac4270579014e15c82bc805f0a2c13d86f6805b19dc0174005800a26d2009c013005901460f685e08013241c004404d90722082022c505136900ee4da89730cfa00ea021c4630772032201fc861018500ee4da837314d20dba01cc1cf183900de4a585f6805f25f4300871f028100ae1a582c0804f119c1f783f5016e10b409f402185ee008409f4025827a15d42fd82388043028c2fe401f8c5e236447a88d080370a441a24017860e0bea008c9b510da0dc2006c25302a1001e6e282de800b137c1228408800717b44d88003000a08cc1e08668800b26c430d8007136200840018005135e004c1e383c9083a169c016883b1041001600189b1000e00841e383c9083a26bc00280730afa00d42d3882110760bba002c005176615145a18155096a0a6c07c8003002226c400380210776368c6e283d50a1a34546c98c130c2a0ce46a983530b4e2f1c59781cf041a0ccc1f5860903b6087c15c800d097e) (ReplayFast.packedGroup 4 0x5c231800a805f077c4d8402d89e6008c06680570035004e0f58075016201f427280130081002600489b480030004305402b801226d200bc0171369003e00789b48053172c4da4027882e26d2012c05d1369007e0ea89b4803b21e44da401b89e605c2009c01306f9005e345871f0de900564da88610021004e056821a802326d4007831a8013001c345800913520a1400784f300220f54436886110f221ec4d98635010a04740fe82d3001a0ed40fd845509f6095c0a189b109c615a2008c285010a00244d4862f001e1a2c38f837301721842004c003002200242438485003e26ca004c68b002a1894017804b0006004400a801b0c4a1a2c279808500f2002400981af055a005c00e401f90da0a1446688d5081a238c0b0804e803b1894315401380d2004a00dc6250d16000c27980850e3e0a1403c80090c56005e43689b3025608bc37a826b037100560018011010a012c345800f050a04640dd8013002a1c7c3178017050a0a840d585490126013c0c988e3119d005e0dc815b0a92024c0c980e7119a020c2c48659072e1afa00ac68b010a0a1408c80130376012c083822902b6058415686f48027000c03684f303f50046042801109ca0b5c23e868b003a006400a82850232057c0fd800d00c10046042847d00961a2c00e80190022)) (q (ReplayFast.packedGroup 3 0x16609800f03a6004400a859d13660f5400e8d93045a047c2dc81fb00ae00b412d805f018e02d432a803d052e14dc01a800d0bd6027c5e3858b02ba04ec019846109a21af430384db1196062400285a51a5500264d8854b0002207c1d48531135e0294042802f135a04cc325802709e60be44d984850012003c00a802b003e0082004c00307cd000600589a90c5e00bc4d68531005200944d789b3004e150c000854b014a002400b8011016a0f54042811f0046006a000c531135e26a431780270a86152c052800f092a047c000801700ae02d4127400b801614c44d7400b936226a4317802f135a009c17c8047024e) (ReplayFast.packedGroup 2 0x220c44104001800220ec4104001800226bc001834d04360b4c4d740038002001c4d78067083a000c250804c800726bc0338245002604ea000c001000614c44d780851a2a0a146628bff1aa600bc4d6854b014a2cbc18381970536002400c83930a72009c2798005000626bc04282850499)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000880000004000000000000200440100000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000880000004000000000000200440100000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000880000004000000000000200440100000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 76, 86, 90, 101, 154, 183, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000880000004000000000000200440100000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)

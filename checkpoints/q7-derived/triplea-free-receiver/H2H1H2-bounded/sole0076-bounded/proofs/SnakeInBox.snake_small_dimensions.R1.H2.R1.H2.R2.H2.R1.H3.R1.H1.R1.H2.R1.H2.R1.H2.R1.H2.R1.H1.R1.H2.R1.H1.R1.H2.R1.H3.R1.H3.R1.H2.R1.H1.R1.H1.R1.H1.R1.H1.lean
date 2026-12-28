import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x63e)) (leaf 0x1ea2d459835)) (.fork (leaf 0xee17c2b853) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c43883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4584b)) (.fork (leaf 0xea1942a835) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23644c859)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1be1842f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a2344280d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e434859) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16a2a452825) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x1021fc3e841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(finish h)⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x108177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x115197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1e23bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x43)) (.fork (leaf 0x16e29c51827) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b234464849)) (.fork (leaf 0x1de1fc3782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718c7)) (.fork (leaf 0x114a27) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(conC h 9 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19224444885) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1822fc58841)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1762ac5182b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1fc3085f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1111a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231c43847)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc6c879)) (.fork (leaf 0x17626c4981b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da394718a5)) (.fork (leaf 0x12621c42883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x820fc1e83b)) (.fork (leaf 0x1e230458831) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2984b) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b859) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca32462845)) (.fork (leaf 0x105169) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422644a819) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13225c0c817)) (.fork (leaf 0x1da2b45282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1d638c35863)) (.fork (leaf 0x1762cc51893) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 98 [100, 114, 34] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ea2d44a835)) (.fork (leaf 0xee15c29817) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15222443885) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1131cb)) (.fork (leaf 0x10c175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1121fb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1101bf)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11221404805)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be1842f857) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1121ed)) (.fork (leaf 0x11518d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452885) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a26c4581b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021f43c861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21842c819) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a32462885)) (.fork (leaf 0xf21a424829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x13225c44819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10714b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x105133) (leaf 0x1131ef)) (.fork (leaf 0x13a25449885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021f43d86d) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x103145) (leaf 0x78070)) (.fork (leaf 0x16e29c43827) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1422744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14a23444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1f23643c859)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 55 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21842c855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a444885) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1141a1) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xbc571238))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4e01c)) (.fork (leaf 0x15229c51827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b2344648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a46c879)) (.fork (leaf 0x1422744d895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11621441803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x102151) (leaf 0xa213424845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3c47686d)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e234464851)) (.fork (leaf 0x1f21e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0x122894))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b226444819) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x620b414825)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc5b83f)) (.fork (leaf 0xd219431845) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464899)) (.fork (leaf 0x1021f43a83d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19231444885)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x16a2944a835)) (.fork (leaf 0xee15c29847) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1b632c4584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10f1fb)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1111d9)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5209404805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfe1842f857) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x19e32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1181f7)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3c841) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x820f41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc216424819) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc3a869) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13225449885) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x64048)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x10116f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1422744a88d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x14a23442883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc51893) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x119882))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444885) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1822844c891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e25c49887) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1322240c809)) (.fork (leaf 0x1762ac4582b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10aa13) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ae31c43847)) (.fork (leaf 0x1da1f43684d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131b1) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2981b) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a23445885) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1f22043c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1aa33462885)) (.fork (leaf 0xf61b435863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14226444819) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc688b1)) (.fork (leaf 0x16a2644a885) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae12423807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622a453829) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x131832))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1021fc3e87b)) (.fork (leaf 0x10f1b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642b849) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444887) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1e43b857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1161fb)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x118a2f)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ae2644b887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x5a09406805)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be1842f84f) (leaf 0x11c808))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a625c4a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021f430841) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c454831) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf216424819) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc34859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c62cc51883) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21a424829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1322540c815)) (.fork (leaf 0x1da2b45288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619431823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0xf3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1e43a835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x18a2944a885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ca38c32863)) (.fork (leaf 0x16e2cc51893) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xf21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62ac528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x380400610b816028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x5d03a)) (.fork (leaf 0x16e2a453827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1b2344648c5)) (.fork (leaf 0x1de1fc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x106151) (leaf 0xc216428849)) (.fork (leaf 0x16e2d459833) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 100 [98, 104, 108] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe1842f85b) (leaf 0xb7567236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b45686d)) (.fork (leaf 0x15a27446885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1121d1)) (.fork (leaf 0x1f22043c869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2a452885) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xde1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1111f7)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3e879) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15229c14827)) (.fork (leaf 0x1de2fc5788f) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3045f89f)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1aa2744a885) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f236464899)) (.fork (leaf 0x1fa2043e86d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22a444829) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d42a835) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603404))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x19a31446885)) (.fork (leaf 0x16a2cc52835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ea2d452895)) (.fork (leaf 0xbe15c29817) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14e25c47887) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd214424845) (leaf 0x3205404805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b446885) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1161f7)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3c861) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1e2304588af) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xf21842c849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x115189) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b875) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x15e23c1780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13a2644a893) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x10317b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x14a22442883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xb215c24819) (leaf 0x119802))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444885) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ba3346288d)) (.fork (leaf 0xf21dc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1822fc50841)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2644b817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1be1842f81f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1161a5) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1ea394718a5)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d853) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0x12789e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x15229451885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19231442845)) (.fork (leaf 0xde1b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1aa2744c895) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c52829) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21d432835) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1021f43c875)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e23a4688c9))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19222443885) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1141fb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1171bf)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x16e2644b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x3a05406805)) (.fork (leaf 0x1d62ec578ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe1842f84f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1161ed)) (.fork (leaf 0x1622844888f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2d452885) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021f43c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588a9) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21842c819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1f22043c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x19a32462845)) (.fork (leaf 0x1d21e434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22644b819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2c45688d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10a133) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa2043e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x105145) (leaf 0x73)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18a29446885) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1021fc3085f)) (.fork (leaf 0x1762dc59833) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x17e2dc59897)) (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15222442809) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee19c2b837) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c629c528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x400608be1782c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e25c43817) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1131ab) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104151) (leaf 0x19231c24847)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b886))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1f21e43a859) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x10d1f7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x116a2b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3045f8af)) (.fork (leaf 0xea1b432863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2744a885) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1f23646a899)) (.fork (leaf 0x1fa2043e875) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622a444829) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x12e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ea2d452835)) (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23c474869)) (.fork (leaf 0x13222443885) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x13225c49817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1151d9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd212422809) (leaf 0x9211404805)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0768ea1c83305606c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b452825) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d638c51863)) (.fork (leaf 0x1021fc30841) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1e2304588ad) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21842c849) (leaf 0x11a884))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1f21e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422644b819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x3205c0a813)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x101133) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f43d875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x108a0f) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1ba2844e895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a29442883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1021e430859)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642a849) (leaf 0xb0559232))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13222442809) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e25c49817) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xd212414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2c851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x42004)) (.fork (leaf 0x15229c51887) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b2324638c5)) (.fork (leaf 0x1da1f43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2981b) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a23445885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e234466851)) (.fork (leaf 0xf21d434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a29451885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ca33462885)) (.fork (leaf 0xda1ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c819) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c628c31823)) (.fork (leaf 0x1622bc5588f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea1a432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2644a885) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622a452829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ea1e43a835) (leaf 0xd95ab354))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744681d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xf21842c857) (leaf 0x1e23b4688cd))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15224444885) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1e43b837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1822fc588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1762ac5188b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfe1842f81f) (leaf 0x11c888))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x1021e430841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e230458891) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x15626c4788b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f21e43b869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca32462885)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1151dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c61ac33863) (leaf 0xc057923a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23bc768d1)) (.fork (leaf 0x13a2644a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e07c)) (.fork (leaf 0x1131a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411822042804) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2cc49833) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 61 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215424819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d45a875)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc49883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x60040)) (.fork (leaf 0x1ce2a453827) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1fc3784f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621441803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ae35469853)) (.fork (leaf 0x1f22043c859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x10e1c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x112a23)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3e861) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x13a25442815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f236464859)) (.fork (leaf 0x1fa2043e83d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1201c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c43883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b845ac40f5804e03d615980f5857a03d615b80f5857603d615a80f5857203d600e80f581ea0afe09282bf998a0afe62a82bf99be0afe63582bf99ee0afe63f82bf99b60afe64882bf99820afe6508cb0804f009c15fc2b91965009e01382bf856a328a013c2bb004f009c64942bb856e0aee15d8c82856f0adc15fc2bd18d90ade15982b7856e316a159c2b105670acc62042b198720ac61358c3a824b0494673400f801e0ac615c82b1856a0ac601382b185760ac615e82b1856e0ac667c82b199f60ac667382b1803a0ac666f82b181ea0ac666282b199660ac665182b199260ac664182b198da0ac662c8125989a04965ca8c4e81eb339c07accb701eb2eb465c401d99ce0076666801d9762333a007c00f003b0aec00ec027003b0ae400ec2b5003b0af400ec2b3003b338c00ecce5003b333400ecccf003b049400ecc6d003b320c00ecc93003b328c00eccb3003b331400eccc7003b32dc00eccb1003b328400ecc91003b31fc00ecc6b003b007407acc4101eb315407ac0f51899007661c801d803a30ea092c2b7024b0acc092cc59024b316c092cc4f024b3104092c1251875003e158800f8572003e15a800f804e003e15d800f857a003e15b800f8566003e157800f9992003e665800f996e003e659800f9946003e649800f9902003e641800f98ea003e636800f98b2003e62d800f989a003e621800f801e0afe6128c2a85770af415dc2bb18dd0af663182bd84da3192158c2b905630ac465a42b9994e0ae60018ca885630ad4158c2b119490ad664b82b584de3262158c02705630ac464a4027857e009e15d8027990a009e643802798ea009e637802798c6009e0138c6485630ac415ac2bf19110ac615a82b1856231ca15ac2b9056b0ad463042b9857a0ae615c8c4a857b0b0415ec2bd186d0b067ff82c19ffa308a15fc2b1057f0aec63842b1856a0ac61588c5e856b0ae415ac2b518910ae615e82b9857230d215ecffd057b3fec61042bb85620aee15b8c5c85630ad4158c2b1188d0ad615c82b5856a30ca15ccffb05733fe460f42b785620ade1598c4485630ad4158c2b118610ad67fc82b59fee3072159c2b105670abc61742b19fee0ac67fa8c1a855f3fd4157cff318310aae1558fba855b3ee4155cb6b1f6d002e0058ea28553002c75042a780163a7a152c00b1d390a8e0058e9a852b3a64005cb611d2d0026004800b97e2002a146c009051b2fbc00540078012001e5f6800a800b0014003cbe5000d0a26002828997c6001a142c005050b2f84003428180120a065db800a80070014001cbab000d00060008003974a000a13bc00104ef2e8c0014275800209d65d0800284df0004137cb9f000509b6000826d9732000a135c00104d72e44001426996da09a65b18b7c84cf2dac133cb6116f509965b1826596da2de2131cb6104c72dac5bb4261943e002a12eca1d0015096e50c800a84b3285c0054257942a002a12aca130015094e507800a849f2834005424d93ce002a125c9e5001509264f1800a84832784005423b93be002a11cc9db001508de4ec800a846b2754005423393a6002a10dc9d1001508464e7800a841f2734005420b9396002a104c00b0413271400442078016081e4e180088407002c101c9c1001108060058201937e00220fec00b03fb26f400441fb932e001a0fbc995000d07d64c9800683e7263c00341f19316001a0f7c989000d079e4b6800683cb25a400341e392ce001a0efc965000d07764b1800683b3258400341d792be001a0e0c95d000d06fe4ad80068363255c00341a592a6001a0d1c951000d06864a78006833b252c003417f800e05fe4a4800482fb001c0bec945000905c60038171928200120b5c92d000505a63dc800282cf1edc00141658e5a002a0b1c72b00150586394800a82bb1c9c005415b8e4a002a0acc7230015055e390800a82ab1c7c00541518e3a002a0a2c71b0015050e32f8006827f1974003413d8cb6001a09dc655000d04e63298006826f194400341358c9e001a099c64d000d04c63178002825f189c001412d8c4a000a095c601000504a62fe8002824b17ec001412389860022090c4c10011047625f8008823712f40044119896e0022086c4b50011041e259800881ef126400440f3892e0022078c493001103be246800881db121c00440e588fe002206bc47b0011035623c8008816711dc00440b188ea0022057c009015f11c400540ad801202b6236800a81570024055c46b001502a600480a988d2002a053c4370009029621a8004814710cc002409f8806001204ec4010009026e1ff800481330fe4002409787ea001204ac3f30009024e1f8800481230fbc002408f87da0012046c005011b0fa4003408b800a022e1f1800681130014044c3e1000d021e1e38000810b0f0c0004083877e0002040c23b000101de11c800080db08dc000406582ce0022031c163001101860b0800880bf0574000405d82b2000202dc15700010166059800480af02c40024055815e0012029c0ad000901460558004809702a40024049814e0012021c0a5000900f6051800480770274000403381360002017c063000100b602f800080570174000402980b60002013c0570001009602a80008047014c000402180a2000200ec02d0001006e0158000802700a40004011804a0002006c0210001) (ReplayFast.packedGroup 6 0x121e52c848794a609a2241cb6f0907151c241c43109032f1c2c6447f940a11fe50381c888fb2d6c23ec325053111e60ba847888f71f5c5ae447982ee11e60bd847996ae11de33d880a866f2d6c19bc337107511d613d8475952e202a219c43316dd11ce33d84738e7a2052217c97f085f10bc5b2429985322d6a238cb5708e32e3c00c446f8b222dba00cc01916ad119e2338f4088bf117c7c5446d88ce3d0a235c4671e8911a622f8f8c88cf3cf4233c2891e7d117e7c3845f851a3e221d6c7850759116e5b7845b8b1a116e051846288b310f423144578616115e5ad84578616115e189845796ba115e3eb883888ab2d6c22ac86908ab1f5c22ac6cb08ab101c22ac1d908ab075c41c43c7878e3d52221c3c71ead10fe1e38f5888733d8c21cc4511ec910de434843790de10de438843796b610de5b884378a1e0a6221ac247086b1f2c0e843ed95ba0fb655383ed96e20fb65b783ed8a8e0fb2219c5470b1510c65b784318a8e1642210cb590843101c210c26508431b0c37d441f848607421ffc37107ff2a9c1ffc3ff16e11056003848488272dbc209c3f708271634209c0a704c5103e437889e87db2dbc1f6cadb07db0fb42c6440b8f9629f2204c86116b9101e33584078d020992150c2a116b51016142840589d60fda1ffc28907fd100e3668b5c88032d7c200c711112d0ffe222840a87fb2a5c1fdc58716dd0fe636883f98dae09921fac39316c90fce20f83f38826098a1f8c869113d0fbe2128b6487db13fc5b743eb95be0fae56d83eb84720fae4fc826887d3106c1f4c41104c50f9e5af83e590ee227a1f1c58d16dd0f8654b83df8b122dba1e3cf51078f00147a943558f220d521e2c30b068d0f0e19d8b5e820f041c1e1c11b04590f0608683c1824208b21dfca7f077f29f41dfc23b077f093c13443bd96ae0ef606383bd830600521d9c17b076709ec40543b193420ec64d3826482e705cc1d8c18903a10ebe5a78b70875b1e0413443ab8fae2d721d4c7d710250e9e06283a78cea0e9e33883a382920e8603a8b56873f2dbc1ccc4eb0b0d0e46003839194620e420facb7103eb2d2c0fac1f516a103c60788266872f18fc48d439592ee0e564b78264872322dc4eb438f89520e1e02681c686ff29fc5b4413383c604ce099826486fb078c132437b8fb20dee0ac883a86ef2d6c1bbc7d906ef1d8441d4375818a0dd60bd837584f2202a19bc33706eb1d6c13443738bee2d5a1b8cab106e32aa41b8cb5b06e314645b8436f8e8a0dbe39a826886db00fc1b6c0c7021106160c2822486cf152c1b3cafd16e10d960268b6486c303141b0c0c1101d0d7e03e8b6686bb16dc5b843558f2e0d560f0835584d20d561468266868b10641a2c40f04c50cf65b4833d94aa0cf64f68a84867316d45b8433796b60cde3aa83378fb220ea19ac67510150cc644b8b5e865f3fc4800400180023c6a196c0011e310cae0008f168653000478a40f581ea378a193c0f51bc10c8e07a8dde863f03d46ee431d81ea376a18dc0f51bb1003e0078d7085830b046ae43198582356a18bc2c11ab10c561608d5686230b046aa42bb857634f2187c2bb1a750c1615d8d3886070aec69b4301857634d2013c0271a550bfe0138d28856f0adc68642fd856e342a159c2b319b10ba61598cd68197032c65e42e7819632ea15cc2b919590b9615c8caa856b0ad464e42e3856a326a0a0c141191901fe03f8c7a85c301fc63c42bd857a31a216fc2bd18cd0ac61588c3e85bb0ac461e42af855e30b216dc2af18550b667f98c1685af2db455c42d596d6157a169cb6106cd0b4644f8b5e803f007c5ab42cf8fae0b3e16682cf8a1e2d6a166c7d7059b1f8c14fc29f16b50b2e39d880a85930c2c164cb5b05932d74164c7d710210b1e5538adc8133117404cc09908c10b1651d8a7c8587090c11240019e2200060008f1281eb375407ac2771bad009e15b80279a22009e01380f481d703a4075c0eb05872d6c161c26305871a74161c28504c90ade15982b7856e0b0a013c2b7004f009c67042b381960ace1598cbe856f0acc15bc2b71985032e65b80cb9972031606280cb96b2032e33f80cb81962d5a161ccdd058733c4161ccf30587007466b42b385660b0e15c8cae85670acc161c2b5193d0ace0a082b38566323a0a0c07f0283050463e407f98ea01fe63b807b80fe01ee5ac807b8c8201ee03d8b56801f0b04007c00f1abd0b066a882c18502354a007c00f058335046a7400f8576003e0078d3e857734c415dc2751a65003e00782bb856e0aee01382bb9a5a0aee69782bb9a2e0aee68c82bb85760b0666082c199c20b0607a82c19a1e0afe67e82bf976a33fa07ac0f519e90aee68c82bb9a2e0aee65b82bb975e32e2013c2b7004f009c66342b7856e0aee15c8cb0856f0adc15dc2b519410ade15982b785763242007c141001d0ace0a082b3856e31fa0a0c14105670af46354141856605061588141855e050662a814198ae05066268141989e050661f81419856050661281419712309a007c00f02830adc0a0c2bb0283009c0a0c2b902830ad40a0cd15028303d40a0ccf50283344c0a0ccff028333f40a0cc7f028332440a0cca1028332c40a0ccc7028333840a0ccc10283330c0a0ccb7028332e40a0ccaf0283327c0a0cc8f028331f40a0cc75028331dc0a0c141057f)) (q (ReplayFast.packedGroup 6 0x3de5b280f7809a03de0e380f7839203de0bb80f782de03de5ab80f784ce03de45c80f781ee0e4a2dbc7d70811163612d858d84aa16362ad858d96d21636543858d848e1636501858d96ca1636601858d940e163654b858d88f216322c9cfbd0b272a5c7df458d809a071a2c5cb710b1712ec2c5c58d0b172d7c2c5c885067d159e5b3856784aa159e13085678ab2159e2b3858b80f6162e322858b96ae162e0bb858b8aba162e123822e8a6b1f5c29a44e78182164a0c3c18b030f061c5b94379845e0de6256837982ea0de60bd8379818a20520c9c25b032709540c9cb6903270f440c9c55b0327059c0c9ca870327300c0c9c7a10327091c0c9c4e703272d7c0c9c88f032715740c9ca07032709840c9ca0303272d940c9cbdd03270f340c9c3cb03270f4c0c9c5bb0327064c1bcc22f06f312b41bccb5d06f30dd41bccac706f3096c1bcc4f506f311641bcc46306f3111425541938012064e2ae819396ca064e130819384aa064e2dd819383260de62c5837996ce0de603d83798ad60de61bc89208b172dbc2c5c1750b172d742c5c22d0b171f5c2c5c4cf0b6d0de65b283798aba0de65b7837984b60de612e837980120de6103837983de0de622c837996ba0de623183798fae0de62228379889e0de65ad83798b7a0de60b7837982f20de613383798a660de628a837989560de6256837980d20de610c83798b160de62cf83798b420de624d8379847a0de61bc8b728b7b2d6c2decb6f0b7b00242dec22d0b7b133c2dec533039d07be0d281ef96de07be00481ef96e207be2ab81ef897607be2bf81ef954a07be0f785bd96b616f656385bd84ca16f609c85bd901616f60bd85bd845a16f626785bd8a66073a2ddc6ef0b771bb42ac419383262d722dbc1b116b5064e2ae819396de064e12a819384b6064e130819384ba064e0048193832616de27a85b7897616de56385b796b616de2d785b782ea16de11685b7839e16de2678532836314cc0e7419396de064e231819396ce064e0c981b1952e06c60d885b7895a16de03d85b780ea16de49085b796ae16de2d885b789fa16de2a585b78aaa10222d8c8110b6317b440941b1818a06c62b888108327113c0c9c44503272dbc0c9c5870327133c0c9c409032706c40c9c5b1032715c40c9c815032720440c9c17b03272b1c0c9c22f0327071c0c9c1cf032701a40c9c039032714cc0c9cb730327064c29a45b196ce16c625685b1829e16c603d85b180ea16c62b585b1823e16c649085b196ae16c62a585b1834a16c645c83f683632d9c0d8c0c5036312b40d8c14f036301ec0d8c075036315ac0d8c11f036324840d8cb57036306c42d8c8b9082516be40885af902616be06285af97fe0e8a273c8950675067e0c6819f833e099a1e8c3d109cd16b62678266884f15f4213c42715b516ae5ad85ab959216ae35288388b4f2da42d3ca050b0116362c68b708b4b35cc2d2c75d1ae908a6114822c8aef01f42bb459d96d2167650385808b2f2e2c0a64595884a164e02681088b2317bc5ab458d954e15fa2c4c3710afd1616563857e8b070af403f4581950a2da22b4cb590ad301d42b4457f96a22dc22bec42308b915ee5b9857b807207322bccea50af322e4753457796ce15de03d857780ea15de490857591522d5a2b9c4610ae711742b9c4170a95141e283855a8acf159c2ac4571817a15c6069854a8a0f0f54283cb690a0f141c5b2456b80f615ae03e85588ad3033c256456796ce159e5fe89248abf227c2afc841102915763cb8b5c8ab72a045b44559923e2d9a2abcb4d16e115565ac8555817a154e08f814e8aa3161c5b74229971a08a22a7c86f16b9152e21e854b888a098a2a4c83b16b511de39e84768a830d1c44f453f952e14fe29c8ada816f02dc29fc3e90a7b032429ec0e7021514d65ad853590d220ea299c1970a670624133452f947a14b62c58b6e81931364064c10901932e9c064452b90e22d72192c71109590c4e1898325864a14ae5af852b90f22d6a294c07d029102de06d80b7816e044a291caa515c5148646085219192123a1dacb67076b0ed4290c025077514760c7851d832a2dca28dc86f113914660a68b588a272d5c289c5f90a272fe42f84485950e12166028a7e836f06ac0dbc1b7090914365b4850d892a143653f850d950214364f6850b944e09a2284c3b516cd141e542850798162a02282c70116b1140e388850396b2140603a814888f711ec5ad44ff816e0326064826289ef281427bc37115c10ede1db8b6689eb2dc427ac86f09eb2be45a84017802e13d65c3801e89e70dc4279c50f15c1005e5ab80178086005e02a801689e30a74278c7e316b913be4bf84b289cf24dc5b344d9821613665c1810e853b0a745ad44c396b6130e02584c3807a0a721ccc39916dd13060bb82c2897f1f1c25fc7d1097f05dc11244bd8f8e228a25dcb7109772a9c25dc87716a112e61798586896f0d341da44b5844a12d611784b580c212d608c82668967280c56d44ad82922d62255c0c3095702d413144a38e72128e3ef8816893b2d6c24ec7d7093b220441d449996b2126637f849998021c0224bc2f10675125652a8495949a09a2249c4ed092713bc405429b85362d6a248ca6309232994134448f8d7e123e3638b74891b1f1c44b448b8f8a2da2244cb57091318fc244c8a90bdd) (ReplayFast.packedGroup 6 0xae215ac2dd05c905060a082b485bb0b8c16ecc8b05bb0b8416ecc5105bd0b6616e82d985b230a2384c0c5021115062a083428abf157c5af414f829e2d621dfc3bf16d1189e33886268c1b18345b444b989722dba0dbc007036d146e28d8b5e8a7f184c29f4497892e2d7a383c3f116bd191e03d8646895f184c2574485890a2da2238c89f16bd007e238801e898b0024262416d850205b214bc29716b51c164328b5c8e0722745af427784ee1efa380ca8716d11bfe4508b5e8dfb21745ae46fb90be2d7237ccb4b16e11bde41a8b5a8deb218c5ae46f3907a2d6a378c83b16b51bbe37d8b588c6709b4319466185021cba075c0030cc1037606e80ea84eb23a45b2415f84ea057a2d9c5b316e116e62dc8b708dd724845b346e791de2d9216bc00713ad09be1b882d6814309bc050434386862d7a19dc33b16bd0d061a08b5e8b1f163c5b746e58dfa2d62370c6f916b117e62fc8b568beb17d45ab414d829a2d6236ac14f16b10ee61dc8b6687ef0a141fb43bb87762d9a0a5c14b16b1005600a8b568da72a0c5b446d191da2d92367c8e716c91b264758b648d8b23945b245f384b617ca1aac1ed06a9094612886c58fd62d6a0accb5d02b30564362c15b10c51b0654986c193f22b8235fc91b16cd0d9e1b38b5c81cf036c073c0e704c51af652d86bd94ba2dd22f9c2490be504fe37c813f8a0a04fe0ce813f83e604fa24dc28d093508f613b823c8d6b1e1435aca2d0f691ace3eb84f0855f0abc62945fb8bf637a2358c5fb1bd51abe2fd8dec8d5b38e471e46a19c7238fa34fce391c751a6e7308e648d33398473346959cc2398a2fbc5f71ce91a4e2fb8e768d1b17dc73945f18be23cda344cf5b1eb917be2f78f828bdb17b47c945e58bca3e6a2c9c5931f81161e2c38fc88d0f17ec6f746858bf637c233fce391c8119e671c8e428cef38e472246739cc239a2337ce611cd5199e7308e6c8ccb17dc73c46638bee39ea32fc5f11e7119762f88f3a8cb73d6c7af46599eb63d8232bc5ef1f0919562f68f948ca717947ce46518bf637ca327c5f71cf9178e2f18fda804f009c6b7464d8b263f0a325c5871f95003e0078d8888a315fc228c45116a9190624f8641832e073a26ec7cd0c4504e609c84dd90161376341826489b7136c26ec4dd04cd18ee2eb863b8ba62dd231cc04d0c73013c472463180fa18c626982248c5f2a5c317c4ed15b518b65b4862b92721172314c7c714f9189e06286278cf6189e0848625807e2d5a311c73d0c471cec311cb570c4701d40c246218e7a2d5a30ecb710c3b06fc30ec1d7169d186e3a5861b8e7209a230bcb5d0c2f112430bc9b30c2f12ac30bc2650c2f1f8430bc5c50c2f102430bc30d029d184e5038b688c2302fc084460f839e183e5cb841e8c1b28142054609954e2b82303c243068d181653e8b688273204c09cc1391015180e12482688c030c2c5b845ff819a098a09fc13f04c917f608785fd80ba0d1a2f9c15904d116d612d82688b37166c2dacb710b6b0b042c444198fae2052186c6c3061b1b2c13242ff8e7e0bfe398849485b717cc5ab42c1861a0b064428b5a857b106415ecb71057b0d1415ec54b0577151c2da42b1940a0ac650382b18486071a093cb59024f1554093c14f024b049c131407f8a962dc200ec01d19d9003e00780278582009e013807f9a82353200ec07f003b0074092c2e919dd01fe092807f855e01fe629807f857a01fe03f82b182820ac615a82b185720ac606582b1803a334a157c2b1055f0abc15dc2d90577305415dcc1305770b6c15dcc2505772e0461340278576009e01382ff85fa0bfe67f82ff99fa0bfe17f85fd9a2e17f65da8d188bf737942fdc2471bcd17de5ae85f78bee17ee5b885fb9ce217ee4418e6e8bef39c42fbc3131cdd17c679985f1850a3cd22f7cf7f0bdf001c7c045ed9f2217b65b485ed940e3e3a2f2cf970bcb00247cc45e396ba178e5b785e39fae178e1b38fd48b0f3f142c3c3711f8d066e54b858682932d640a4c14d029305240cdcba9033517865b485e194062a1a0cdc45d033711840cdc099033702440cdc0a504c506460cd819183222dca2efcea50bbf22ac75345db9d72176e75d85db91a2176e4628b748b9f037c2e7c0e116e517365538ade8b9700fc29e45c98a6607222acc6e50ab31b9c2ac45c790722d6a2e2cb5d0b8b1b442e2c7e10811170e30c8b568b83098c2e0c09d0a850cfe19f8b5e8b7f2d9c2dfc9250b7f1bac49045b796ba16de43485b68b7700fc2ddc4d90b77027c064458d96ce163631f858d915224822b3c50f0b11064e7f48fea81ef03dc0c9c1930acf2d642b3c2fb16dd0e4e08f8393824e0d120c9c0f70327096c0c9cb69032709540c9c3d103272a1c0c9c55b032700240c9c19307272d7c1c9c2f116dd064e60181938fa2064e5b781938e22064e17b819396ba064e503819383260e4e5018b6483272f740c9c04d0327071c0c9c109032707240c9c17b032705e40c9c0c5032720540c9c53303271f5c5ad40f784b603de12a80f796d203de1e880f78ab603de54380f784c203de0c980f796b203de50180f796ca03de5ee80f7879a03de5b380f78ace03de37580f7924203de12d80f784aa03de2ad80f796d203de54380f796de03de50180f7980603de50380f7801203de2c680f78b0e03de26780f7848e))) (q (q (ReplayFast.packedGroup 6 0x2d6c38fc5330e3f05ec38fc10303951c7610681488e370f4438dc5070e370f3438dc2590dd51c662a2871796e21c5e4378b5c8d4f21a45ae46a58f5e089233bc86b16b9193e3eb86f4846308b4118c2310c9f1d0c1d0464b8a66073a30fc6bf0c3f1bac30fc19d071307c4132418d871206360c6861f82f6187e3d4861f848e187e1e0861f8a92187e0cf861f8206074230bc9330d89152644785498c2e15263fd85499596152230bc88f0c2f2d6c30bc7110c2f2d6430bc6170c3f1f5c5ae461796b6185e06286178a92185e4088617954e185e05e861781a6185e5b886178a8e16ba0c6c389031b2da40c6c17b031b1ea40c6c247031b0f040c6c88f031b063430bc6a50c2f25f430bcb650c2f17dc30bc19f0bf7091c2fdc4350bf72e5c0e745f796b617de37985f78fae2d720c6c389031b2da40c6c17b031b1ea40c6c247031b0f040c642c796e20b1e25d82c794e60b1a0c6c247031b223c0c6c17b031b040c0c6c6a7031b10d40c6c1c7031b184c0c6c0ef031b2b6c0c6c267031b1fec0c6c18d0de50e260bd83898f520e26123838987820e262998389820a0e261c4845c871b2f741c6c427071b0ff41c6c1ff071b05b41c6c267071b12840e7438b81760e2e068826287132da41c4c7d1071305ec1c4c1d10713073c1c4c61307130e241c5cb6507171f441c5c3d1071705ec1c5c97d071717dc1c5c38b071b0e340e645f782f617de36285f78c3e10d22d7c54b0b270d1423145879daa3bba2c1ced51dd515967558ebc86033aac761429586020a522b1ce0b0c9d0b9e70582e685bf0b7c6fd42dd85ba37ea236cd8f1b510c466c78dae8573359c6bc42b59ace35fa151c2b5057105062fd814182820a8e151831186220c0e18185f6862b110430b43038b260c0e2c382df85be0abe2c182af855e1592159c5af16b10abe2b182af88da0abe1578314829f1c440a742af85660c0a065c2af01950ba615782e8803b0abc00e4649855e1c5a2fdc2af0ced0506157814085470abc1514311855e0c422fbc2af0c95164e15785fa8b0f0abc2fb42df855e0b7a2c1c2af0b25159615785868ac70abc2c1446d855e11b218ac2af06290c0e157830285670abc15945619376192228fca6b14d112c628f84b086d7147c1b544e58aca158a1b4c56506d10ade2b084e4803b007415b4717803a341a174c2e90e2d032e0658d028e2f032c68442b381960aca2f1c5e31fc51a363468fe285573ebc15546999f5a0aaa22fc45f1f4910fe21f86988d131a2434c470b887e3db2358c6891ed9000677d80008d0f3bec34346af9df21a1a356cecf1dc519ce7678ee48017002c75a465b8ce63ad2191c65b0645199632d86648cb3196433246a19c0a386a34fce051c3903d66dc80f48be336ec07a446b9b7617c2007c00f1b410c3e0078d9e85fb0bf418742b7856e11aa065c0cb19d51a6e7f38fea85b3309416c4467984a119a349cc2708cd110e2218fa2878f0f1c3494699878e3dba34ac3c71ed10c9e1938f668d270c9c7b540cb8196334a00ec0cb0039178e7e985e28d1b3f442f142ab9f6a0aaa156cfb30559117e7bb845e887f3cac21f46899e5210fa000cf0f00011a1e7868000865b3c2c19646859e120cb2195cf07065519fe782832a86533c0c19446799e020ca233bc6771d7d05060a08eac8cef0504754400b9d2a002a339ce9300150aa674882a88cdf3a3c15442a79d1a0a9a333ce8b054d0a9674482a48547199c15142959d0a0a8a0a0c1410529199e0a08e868647397c19146659cba0c8a18fce5b063d198e72c831e863b395c18e465f9caa0c7218dce5306351976728831a8623197418843019c9a0c420a0c141060119760a08e4e8cb738dc33b46599c6a19da32bce330cf1195671886788ca738bc33f46519c5a19fa327ce2b0d41193671486a08c97192c35642e79c4a1ab20a0c14105cd192e7138141828238222fdce0d028305046fc45f7828237f207acdd101e917c66e980f485cb373c17245ef9b9a0b92171cdcb05c517b66e482e285c3371c17045e59b8a0b8216fc5e505bd0b766e082de8283050416e45e59b8605060a08da68b2736ac0a0c1411b19161e6c88141828235da2c1cd7b028305046b2446d828235a218ccd4b06310c5e6a48316862b11b418a42b99a8a0c520a0c141057111b60a08d46861f349c187446b9a4a0c3a182cd23060911a66908304860711a418142b59a3a0c0a0a0c2b5028111a668f82b5856a3402159c2b51a090076159801c85d30ba400e42b599d20ad615a8cd0855f0abc2c1432f9fde0cba16ccc1305b1119e60a82d885570aac32542ad855a161a155c2ab0c990ab6156859288bf117c32944438886179222fc45f0ca9110e22185ec88bf119c23444438886117a233cf7d0cad110e7bd85ee887f10fc32c43c7878e196a193c3270d1110fe235843e878f119c2214327864e0f1a235c46b1e9d119e2338f4c864f0c9c7a5446b8bee11aa233c5f108d90c9e19384668bef3cc432e45f19e5e197a193cf2d0be10a5674182948647199c327431f8cde198a18ec6730cc90c6e34c869286231a6c2fb43018d1a0c06725869485cf388c34f40f581ea1942172c3270d090b8e191868685c30c7c35742df863a1ac216ec5fb05bb36fc18d42b99a860c420a0cd1b0601032e0a080ca856b0ad417341418282) (ReplayFast.packedGroup 6 0x1abe77486af91f63b9a345cecb0d173b1c345c6af0d151cbe230872f8b420fd2082c1050e5f030c397c0b50e4b152c23143f588c20fd62b983f58b321ca2161c5450587151c161c71105872d64161c10305870c4c161cb5b058714cc161c729058715cc161cbdd0587118c161c4450955006e5b2801b96b2006e0a6801b8292006e113801b8086006e016801b8796006e5ee801b88c6006e227801b8ae2006e2a5801b96e6006e159801b812a006e01c801b8fc6006e1fa801b80360a5a01ec235007b1c4401ec4d7007b00f4161cb7105872da4161c3fd05870b0c392c42b0e4b25f4392c45d0e4b2d94392c3cd0e4b2d9c392ca250e4b0fec392c27d0e4b0acc392c1550e4b09a438fc9ed0e3f2a8c57042c389ae0b0e3d882c382f60b0e5ac82c395b60b0e39682c394ee0b0e39182c385861c7a01ec4d7007b1c4401ecb59007b151401ecb5d007b0ff401ecb69007b1c9401ec42b007b118c01ec599007b168401ec571007b0acc01ec7d7007b1f8c01ecb5b007b0fec01ec533007b025c01ec297007b00f42a5472587fa1c965ac872589661c9656d872596ca1c964f687258e461c92393c86f16b91c2e5ae870b82f61c2e121870b878a1c2e118870b96b60ffe1aa864e81372da404dc7270137026c1ffc4d707ff086c1ffc0c507ff0d9c1ffc3fd07ff0ffc385c42b0e172b44385cad90e17118c385c45d0e170f44385c39f0e170fec385c27d0e17149c385c8110e170554385c70b0e5f2dc4397c4950e5f15fc397c88f06fd1c2e2d0870b8a961c2e3858b5c87ff2da41ffc71107ff2d641ffc09b07ff135c1ffc72707ff0ff41ffc7b107ff05ec1ffc3ff0e5f2dc4397c72d0e5f1c8c397c2250e5f090c397c2470e3d1cb64f6872d95462b921ffc71107ff2d641ffc54707ff15141ffc72b07ff2d941ffca0307ff0ffc396c6c50e5b1854396cb570e5b02ec396c0d10b5d1cae5ac872b89ae1cae1fe872b84361cae0bd872b88461cae2be872b8e4a1cae231872b87961cae1e8872b87a61cae034872b8e461cae227872b84121cae146872b93da1cae133872b95ca1cae1df872b830e17ea393c09b0e4f135c393c7b10e4f086c393c0c50e4f05ec393c7270e5710ac395c97d0e572d94395cb690e570ff4395c4630e571174395c3d10e570f34395cb670e572894395c3fb0e5709f4395c0970e572044395c1550e5709a4395c9ed0e572b84395c3bf0e570dc4395caad0e572a8c395c2470e572d6c395cb710e570f04395c5330e571684395c54b0e53012c394c03d052d1c9e04d872789ae1c9e3d8872782f61c9e388872796b21c9e5b4872787fa1c9e259872795be1c9e56d872796ca1c9e11c872794ee1c9e3918727844a1c9e392872784861c9e38f8b708e4701d4391c07d0e451c960a6872582921c96021872597ba1c9623187258a961c9604b83fa8e472d9c391cb570e47289430d471f85a21c7e4378b5c8e1700f435943d592fa0f5656c83d596ca0f561ea860481371adc04d46a78dae1bea348cb590d232934348c4950d23186c348c1550d232d5c348c0cf05651a2e76f868b9db61a2e77a868b9de21a2e34286378cfe18de79286379e4618de38586378d2a18de7ba845e87ff1c7c5ac418d8c362d5a081c86916b9026e0c6809b82f6026e388809b96d2026e081809b81360ffe39083ff96ca0ffe21183ff8afa0ffe25483ff88c60ffe1e883ff8a0e0ffe30283ff846e0ffe10583ff959e0ffe09883ff8c960ffe5ad83ff8d4e0ffe2a083ff839e0ffe2d083ff86ee126a04dc10301372da404dc18d013705ec04dc71101372d6404dc72101372d9404dc71d013704c404dc09b07ff184c1ffc59d07ff12841ffc60507ff2b6c1ffc26707ff0f441ffc23307ff0ff41ffc28107ff05241ffc45d07ff11841ffc09907ff12541ffc07107ff01a41ffc1ff07ff02441ffc0a307ff2dc41ffc26307ff113c1ffc44b07ff012c1ffc04907ff061c0b6409b82f6026e081809b831a026e38e809b8262026e04d81b183622d6a04dc18d01371c8c04dc17b0137040c04dc71d013704c404dc09b039d04c6004813186de0f0204dcb6901371c7404dc17b01371c4404dcb5901371c5404dc70f01370d9c04dc5330137067c04dc5f701371a2c04dc69101370ffc04dcb5d013716dc04dc6f50137054404dc7a7013704c404dc63101372d9c04dc09b0c6f1e2c31bc3eb0c6f08cc134409b8e42026e5b2809b96d2026e5ac809b813618de5ba863780ea18de497863796ae18de2ad8637949e186a1ffc7fb07ff209456f409b96b2026e0a6809b8292026e021809b814e026e5ee809b88c6026e31b809b96ae026e068809b8716026e2a5809b8892026e04d83ff87fe0eba31bc3cd0c6f2d9c31bc5070c6f186c31bc71b0c6f293c31bc63716e91c8e081872382f61c8e35387238e321c8e5ad87238a66073a38ecb690e3b27b438ec5810e3b08ec56e449b892a2dc20eac49b03ab07541334103831a040e0bd81038e22040e121810385a2040e353810396b6040e38c81038a66040e38e81038e42040e5b281038952040e08181ca8e432da4390cb590e43280c390c6050e3f0f4438fc9330e3f0d7c0a4471d96d21c760c6871d8e221c7638f871d8c261c76302871d95b61c761e8871d8e3a0ff238fc18d0e3f090c38fc2d10e3f1a9c38fc7190e3f)) (q (ReplayFast.packedGroup 6 0x1a460d886918b3a1a465ad86918a66073a327cb590c9f1184327c3670c9f1664327c5a10c9f193c348c4d70d231c84348cb650d2315cc348c11f0d23015c348c0510d2316dc14e464f96ba193e230864f8b42193e2cc864f88ba193e1e0864f87fa193e116864f89de193e1aa864f96ca193e167864f8ae6193e5ad86338a660d7a307c5030c1f2d5c307c74b0c1f1ce4307c7110c1f2d64307c4ad0c1f1c54307c70f0c1f090c307c2470c1f08fc307c20d0c1f0b44307c3fd0c1f19dc307c7190c1f040c307cb5b0c1f14cc307c5490c1f10ac307c97d0c1f118c307c45d0c1f2d94307c3d10c1f16ac307c9ed0c1f1c8c307c2690c1f141c307c4950c1f2dc4307c59907a916ae1df8ae08a93040c2a4c6770a932b7c2a4c4b30a930fac2a4c3710a932d942a4c3d50a932dc42a4c86f16b90f565ac83d5895a0f5603e83d596ce0f5651283d580e20f5636a83d580420f5603d83d586260f565ae83d586be0f562b983d58a0e0f5638d83d581ee0f561e583d597ba0f5652783d584b20f562f383d591720f5623183d58e4a0f5602d83d587ee0f565b983d589fa0f5613583d585660e7e5ba839f908618ca1afc05706bf014414b42cf96ba0b3e1b382cf8206193a163c35304c50b0e4d9826483632da40d8cc0f03631c8c0d8c9ed06fd05164378b5c8137103404dcb6901371c9404dcb710137143404dc3d108b900f60bd803d8e2200f65ac803d86ce00f604d803d846a00f60d8803d8f5200f6447803d848e00f6318803d96ce00f60a2803d96ca00f20a2cb59028b22a40a2c8a5028b2d5c0a2cb8b028b05340a2c22f028b029c0a2c38b028b2d740a2c5c5028b0a24098c35502631a9c132403d82f600f60d8803d8f5200f6123803d878200f604d803d807a04c65b481318262051611a814589520516325814596b605165b8814586ce05162a481458b1605160a28494836300f40d8c711036306c4161c42b05871174161c1310587026c161cb69058708d4161c3d505872dc4161c3670587135c161c72705870ff4161cad10587183c2bf41b18e2206c604d81b1807a06c65b481b1826206c65b881b1846a06c60d882c396ca0b0e39082c382f60b0e5ac82c38f620b0e26b82c38e4e0b0e16882c384860b0e31882c3844a0b0e5b382c380ea15d20d8cb71036315f40d8c3d1036306c4161c50705871814161cad50c1d06c65b881b182f606c65ac81b18f6206c626b81b18e4e06c616881b187fa06c639681b1848606c6391822482631c44098c09b026300f4098c17b02632d64098c54702631514098cb5d026304c40d8c42b0363118c0d8c445036315c40d8c38b03632d5c0d8c743036306c4161c247058718c4161cb67058722a4161cb65058712a4161c64b05872b5c161cb5b05871f5c15941b18e2206c621581b188ba06c60d882c389ae0f520d8c23503632d640d8c367036306c416141318a8e04c63888131813604c601e813196d204c611a813182f604c65ac813182620b1e3d482c7848e0b1e31882c796ce0b1e16782c786be0b1e5b282c7858e0e7e454839f8b5e0e7e0688b5686bf223c1afcb5d06bf15141afc0c506bf05ec1afc71106bf2d641afc36706bf108c1afc57d06bf12a41afc46306bf0f441afc64b06bf15c41afcb5b06bf15241afc7d706bf20441afc6f506bf2b541afc5f30e010b3e2a282cf8a8e0b3e5b482cf89ae0b3e1cf82cf8b5e0b3e16382cf8e562d92098c54702631c44098c09b026300f4098c17b02632d64098c131059f2d94167c2c7059f16bc167c0d1059f2d5c167c743059f22a4167cb67059f18c4167c4d3059f090c167c1b105a10b1e5ac82c781760b1e02182c796ae0b1e0a682c791520d7a0d8c10303632d6c0d8c3fd0363143c0d842c38e160b420d8cb5d036315140d8c0c50363040c0d8c31303632d6c0d8c53303630b3c0d8c733102104c601e8131884604c623181318b3204c62d08131858604c6168810584860d1a01ec09b007b08d401ec17b007b1c4401ec367007b00f4082cb69020b0414098cb71026304c40d8c42b036325f40d8cb6503630b1c0d8c7a90363223c0d8c24703630f040d8c45d03630f440d8c691036312540d8c60f03630a040d8c155036306c42d5c5ab0e83065c13346918afe1a4656687008c1f295434842c788560b1e5b882c7846a0b1e19e82c788ba0b1e1e882c78a0e0b1e30282c795a61a42098cb690263026c098c03d026308d4098c17b02631c44098cb5902630d9c098c131058f2d94163c4b3058f1fec163c721058f1ea4163c88f058f091c163c631058f2d9c163c8a9058f2d5c163cb8b058f08bc163cb5d058f0d5437a4131820a04c65b48131813604c611a813182f604c61b3813182620b1e3d482c7848e0b1e163860f8782183e5ad860f8a6617ea0d8c17b03630a040d8c7390363099c0d8cb57036312840d8c045039904c65b8813182f604c61b381318e8204c61688131848604c609881b18ff606c61fe81b1821a06c60d8860f96b6183e299860e83632dc40d8c17b036312ec0d8caa7036312540d8c281036305140d8c7390363099c0d8c6f103632d5c0d8c1970363011420f413182f604c656f813195b604c63968131954e04c63098131826206c23a0c86f16b9024604882628e6f113439bc45316e51cce138829e820b1c44082cb590209) (q (ReplayFast.packedGroup 6 0x2da41c0c01b070305ec1c0c4cf070308c41c0c3fd070308941c0c023070301d41c0cb5707031ce41c0c63107032d9c1c0c1d50703129c1c0c227070301c41c0c07b0703001c1c0c5990703112c1c0c44f070316841c0c26b07030f441c0cbdd070316ac1c0c9ed07031c8c1c0c269070315741c0c71b07030b3c1c0c8b907032d6c1c0c415070314741afc4f906bf1c941afc35f07031ca40a7426b844e09ae2d0826b889e09ae225826b8b3209ae22e826b8ae609ae215826b87d609ae2ae826b859e09ae5ad826b8a3a09ae1fa826b86be1b52113c463044f2f74230401b96d2006e01e801b800e006e388801b96b2006e3e8801b8036089e3a182278e6a089e5ab822780ea026e0f7809b814e026e388809b96b2026e192809b8292026e021809b81a2026e1c5809b87a2026e04d822796ca089e501822792fa089e1df8adc80372d7400dcb6900371f4400dc03d0037001c00dc17b00371c4400dcb590037133c00dc2430037091400dc23f00370b4400dc1910037040c00dcb7100370c4c00dc3fd0037089c00dcb57003701d400dc5690037006c135c1550565089e388822796b2089e01e8227899e089e5b482278fa2089e5ae82278486089e0c8822796e2089e1fe822785a2089e18982278206089e5ad82278cee089e11f8227848a089e003822782f6089e38a82278e1e089e39c82278036089e03d822780d2089e03e822796ce089e0ea8227844e09ae1e8826b879609ae5ee826b8b5609ae231826b93da09ae2cc826b889e09ae391826b84d209ae5b9826b8a3a09ae2ad826b81ee09ae38d826b84d60e061ea83818e660e06527838184b20e062f38381873e16c2113c313044f040c113cb5b044f1174113c461044f15cc113c42b044f1664113c44b044f113c113c51d044f1ca42a4401b8e22006e1fe801b96b6006e192801b829a006e0a4801b844e006e1e8801b805a006e2d5801b8c26006e501801b96ca006e1e5801b97ba006e231801b8b32006e02d801b8a3a006a15ec93316cd07be38881ef96b207be2cb814e832321bc168403d807a06460c881ef8e8607be2818b56836312542ad419196d206460d881918e2206465ac8191807a064636a8191895a06460108191814e06460bd819186ce0646281819180fa0646038819196ae06465b381918e7206463a5819183de06461e88191857a06461e08191870206465ad81918a660646325819183a20646309819189520646027819196ca064645481918d8a0646215819188c60646041819186d606461eb8191880a06461ed819189ca064616a81918e4a06462d081918b3206421c0c3d10703029c1c0c11707030d9c1c0c103070316dc1c0c3930703047c1c0c4630703020c1c0c187070307441c0c36b070310141c0c5af0703098c1c0cb71070311241c0c4950aad0dae5b3836b96ae0dae45c836b870a0dae169836b87ae0dae1b583dc857b1c4415ecb59057b01f415ecb67057b029c15ec243057b091c15ecb5d057b0e0415ec413057b0af42b5c40f16e10af65ad82bd8a1e0af616882bd90de0af621b82bd86260af602882bd857a15ae2d7856b89d615ae2a1856b89520752209c10305a10e0620983818a660e061c08b5a88271c64168438182060b420f7c42908b9045e02d8117822e164a0d8c03d036306c40f7c74303df140c5ab41b196d206c601e81b18e2206c65ac81b18daa06c625681b1804206c60bd81b18e2a06c638781b18a0606c603e81b180e206c65ab81b196ce06c630781b1878206c60d881ef83de0e060ea838187960e065ee838188c60e0602d8381830e17ea0eacb6503ab25f40ea426196ba09862998261833e09865ad82618fae098616782618de2098607b8261955a09a20f7c71103df1c3c0f7c71503df00f40f7cb6903df140c0f7cb5703df05ec0f7cb5903df1b540f7c4ad03df1ce40f7c60f03df06c40f7c88f03df0f040f7c74b03df01f40f7cb6703df01ec0f7c0a703df0d9c0f7c45d03df11840f7c09903df10ac0f7c1d503df105c0f7cb5d03df098c0f7c11f03df16dc0f7c6fb03df10240f7cb5b03df0d540f7c7fd03df1fec0f7c53303df08b40f7cadf03df2b6c0f7c3eb03df135c0f7c37103df184c0f7ca7303df29ec0f7c26103df06440f7c56b03df1bac0f7c5a103dd07565b281d59152075650181d58c2a185a0c8c11f032316dc1af4187830e06460c8826683631d2c0d8c73903632d640d8c4ad036301f40d8cb6703631b540d8c58b03630f440d8c1d503632dc40d8c495036306c42ad41d596b2075636a81d5895a075639c81d58e9607562c581d587a207560bd81d58782075603e81d596ce075603d81d583aa0e062b6838189ae0e0639083818c0a0e065b2838193da0e065ee838184d20e06231838181ee0e0638d83818b320e0622283818b420e061678381916a0e0645c838196b60e06319841283ab2d740eacb5903ab1b540eac4ad03ab1ce40eac74b03ab162c0eac3d103ab05ec0eac3c103ab0ff40eac22d03ab16ac0eac35503ab184c0eaca0303ab27b40eac2cf03ab2d940eac72303ab09a40eacb5b03ab2f740eac50703ab14cc0eac3c503ab118c0eaca5303ab29440eac1cd03ab0b440eac59903ab0e040eac1d507a9162e0bd858b8782162e5ac858b80fa162e5b3858b86ce162e327858b96e2162e24a858b8b16) (ReplayFast.packedGroup 6 0x8640c8c20d032307fc0c8c075032301a40c8c07103232d740c8c15d032311740c8c099032312440c8c41703231b540c8c2630323193c0c8c0570323047c0c8c05103232dc40c8c5b7032306442a0c86f0a832d6c2a0c4090a8314cc2a0c7df0a8315042a4c29b0a9312542cd415d96d205761e8815d879605760ae85498c1a15265b88549889e15262d085498b3e15260c38549847a15ea248c2270923028c248cb6909231174248c0990923105c248c263092302f4248c81509231f5c248c7df09232d6c248c53309231cbc248cb7109231254248c5a7039d05765b4815d8e2a0576387815d87a20576283815d82ba124630684918362124652e849194b6124608184918502124631d849196b6114e2fc8453809e09da1bcc01b06f3077c1bcc4d306f32d9c1bccb6906f309ac1bcc71106f32d641bcc4d706f31c841bccb6506f3089c1bcc4cf06f30e9c1bcc71506f31c3c1bcc36706f30c941bcc14906f30f441bcc50706f32d741bcc45306f32dc41bcc19106f306c41bcca5d06f3296c1bcc86f06f3090c1bcc15906f31f7c1bcc63b06f319841bcc35506f1114e08684538ae2114e2cc84538b42114e40a84538fae114e5ad84538a660b320aecb6902bb1c540aec70f02bb0f440aec50702bb18140aec1b102bb18340aeca5b02bb184c0aec28102bb0574229c5f908a71a8c229c04f08a709dc229c1cd08a7067c2fb44238e22108e5ac84238846114e5b284538c2a114e1ab8453864a114e0a68453814e114e021834483bf077c229c01b08a71c44229cb5908a70e9c229c49307f508e65b88239944a08e6518823984d208e624a823986fe08e611c857e88273d8c209c2c31ec90f567d483d589223e9a1abc07b06af01f41abc07508a5077e00d81df8e22077e5ac81df96ba077e1fe81df83be0d5e5b483578f960d5e3e383578fa20d5e226835786ae0f565b283d5874e0f5640583d5902e0f561d983d589f60f563eb83d587820f562fd833d8a662d6a0efc71103bf2d640efc3fd03bf006c0efc41303bf2d740efc71103bf2d640efc3fd03bf006c0efc67503bf205c0efc7d703bf202c0efc25103bf2da40efc4a303bf11340efcb6503bf089c0efc1df067b0f5419ecb71067b152419ec07b067b01f419ecb67067b28ec19ec26b067b1ad419ec33d04d11526192854984fa0fea26ecadb09bb08e456f44538b22114e4548b6683bf1c440efcb5903bf0ff40efcb5d03bf006c0efc36703bf0e9c0efc39f03bf202c0efc81703bf2d5c0efc25103bf1f7c0efc7e103bf1f5c0efcb6903bf11340efc17503bf2d940efc22703bf0f540efcb7103bf21bc0efc19103bf090c0efc63103bf08940efc22d03bf15040efcb6703bf01c40efc06903bf01b40efc26b03bf12540efc55703bf15fc0efc1df08a726cc229c73708a70994229c03908a725ec229c2b115b50f565ad83d58a8a0f562b883d58b420f562cc83d587aa0e121c9c269072712541c9435796b20d5e3e38357874e0d5e3e88357889a0d5e1cf835790160d5e40b835796ca0d5e0ba83578fae0d5e112835787820d5e5ad835780f60d5e2fd83578a660d5e2538357882a0d5e0e3835786ae114e027859088272d5c209c075082511364be84b288270c941fac0c507eb033c40543d589f60f56299829e873f2d641cfc3a7073f15a44054393954615fa1c8cb71072312ec1c8c7d909290b0e4da82c2870b05d413f4381894e0e06250826686bf3ea41afca5f1f4d09de13382778a6609de25081cc84d72a4c135c9f9072105760ae826b8bae09ae0b1826b8ba609ae31d826b8d7a09da118cc0f06fd026e2be8b64807b098c01ec345007b1124231401b8e22006e00d803d96b200f601e809b8e7a026e5ab809b80ea026e0a4809b8a06026e05d809b83de026e053809b81a2026e2d7809b96e2026e04d823189ae08c6306823187a22da204dcb590137188c04dc4dd01372d7404dc19101370ccc303403d803600f639e803d96ae00f6388803d96b200f603a803d8e7e00f6398803d829200f65b4803d940a00f63e5803d87a200f62d5803d8c1a00f626b83fc803700f400dc01b013713a404dc4cf07f5006e01e801b800e006e388801b96b2006e5b4801b8036026e3a1809b8e6a026e5ab809b80ea026e3e3809a8037006c118cb69046300f4118c007046305ec118c71104632d64118c367046318c4118c4cf046308c4135cb6704d70894135c02304d701d4135c07104d72d5c135c73904d70754135c4a704d7089c135c38104d7223c135c26b06bf2dc41afc49506bf12ec1afc55706bf2d6c1afc44d06bf114c1afc51d06bf01340e6426b8e2209ae5ac826b844e09ae253826b899e09ae1fe826b874e09ae1b3826b8b3209ae225826b889e09ae2d0826b84d60d7e5ee835f87260d7e5ad835f8a3a0d7e0e6835f870a0d7e1af8414872711141c9cb5d07272d641c9c5b707271f5c1c9c811072715c41c9c127072713ec1c9c35107ed0e065ae83818e220e065ac838196d20e060bd838180360e06318838196ce0e0601e8381899e0e06112838180ea0e065ab838183aa0e061138381894e0e0639c838180e20e06118838180460e06003838186ce0e061c0839396e20e4e24a839390de0e4e25d83938aae0e4e5ad8393889a0e4e22983938a3a073a1c0c71107032d641c0c03d0703))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a1a8c4f906a30d4420a43459e3e0d161e88f1c852f3c9c14bcf23052f10fc14bc45f052f3dd414bc695052f0f1c14bcf63052f3d9414bcf21052f26dc14bc679052f2dd414bc2611dd909de1e8860484632d9c118c07904610986774826192023b9a118c4b716cd08365b8820d954e083625d820d94e62b820f7c37303df17440f7c5d50d79077e0aa81df82a21bd20c8c2310b01055e0ab837282db04ec1be415d89aa0fea0a6c533053505265018b64828b056c37b41318a660a6208bcb57022f0b6c08bcbfd0bf1034e55385c681a301ec35240bb96ca02ee30a809991521b12025c0f70df501265538b5a807b040c168401b96d2006e098801b87a2006e0ef801b89ae006e024801b803600f6388803d96b200f61b3803d809600f65ab803d83de00f603a803d814e00f6192803d817600f61fa803d81a200f62d7803d807a026656a8099959602661d78099911e1812025c71100972d64025c04b013301d404cc1df0133006c04ccb690133135c04cc1310133012c04cc2190133083404cc4cf01330f4404cc60d0133012404cc10d0133134c04ccb670133075404cc4a901331c4404ccb59013319d404cc4230133118c04cc083013309ac04cc069013307fc04cc033013301ec04cc56d0133116c04cc15d0133223c04cc09901a71b54069c11701a7061c2fd404b8262012e388804b96b2012e0ef804b829a012e053804b8092012e192804b8086012e1a2804b88c6012e33a804b96d2012e26b804b87a2012e2b6804b8036012e269804b96ce012e0ea804b84d6012e254804b81a6012e40a804b9016012e56a804b8c0a012e380804b911e012e025814596e2051624a81458fbe2d72069c0d30b8104c60248131803604c6388813196b204c622e8131829204c603a813196ae04c633a8422817b2a4c05ec9ff017b229c16b4049828a0126447804983be012600d80498e2201265ac804986ce01261238049899e01265b480498f8e012602480bd96ae02f60f780bd80ea02f61cf80bd8a0602f606880bd817602f60bb80bd814e02f654980bd952a02f613180bd845e02f614480bd96ba02f62e2813080930514024c1df00932da4024c7cb00931c44024cb590093006c024c4d70093133c024c3a70093223c024c4d300932d9c024c10d00930754024c26b0093089c024c049017b0f4405ec3cb017b0f4c05ec191017b01ec05ec219017b07fc05ec075017b01a405ec099017b1b5405ec05b017b061c2fd4099814602665b480998f960266123809986ce02660b6809996e2026605e80999016026640a8099813209861c882618e0209865ad8261892a0986140826182ca114a05ec7cb017b02f4130c0d304c317ec130c26304c3111c0c3416d8b4205b62cf816d8ae205b62cc816d889e05b65ae816d902a05b60c3816d8fc605b63eb816d847a05b614b816d96b605b65b9816d802205b601c816d82da09da0c8c1df03232da40c8c1450323223c0c8c4d303232d9c0c8c1d503231c440c8c01b03232d640c8c3a70323135c0c8c26b032301240c8c3d303230f2c0c8c3d10323089c0c8c7c703231f2c0c8c4cf0323091c0c8c10d03230d9c0c8c325032305340c8c05b0323012c0c8cb5d03230644130c22f04c300b4130c1870bf506465b8819196d206460ba819186ea064640a8191813206463ef814f892a1c0204cca730b09012e267804b821a012e2d0804b8ae2012e2cc804b96ba012e40a804b8fbe012e3f1804b8fae012e130829e80932d64024c2270093028c024cb6900931f1c024c7cb0093133c024c24700930434024c36700931174024c09900930524024c41700930864024c1ff0093098c024c04900971b54025c0570097047c025c05500972d74025c5b700971024025c7df00972d6c025c533009705b4025c38d00970e04025c9ed009716f413440498132012611380498146012622e8049882e0126131804980e20126034804980ea012603d804986ce0126024804b8096053e05e814f9016053e40a814f829e06465b88191872206465ad81918a6606460b6819184ee064602781918bf206460b28191892a06462c2838c829f089c0a7c44b029f113c0a7cb5d029f061c0a7c7d70e5d05160ef814580360516388814596b205161b3814589ae05165b481458e4205165b28145844e05160518145829e05165ab814580ea05161cf81458a0605160688145817605160a48145871605162a5814587a20516224814596e205163028145828a064656383ae829f1c440a7cb59029f077c0a7c4d7029f1c840a7cb65029f089c0a7c4d3029f2d9c0a7c01b029f2da40a7c4cf029f04340a7c26b029f06440a7c613029f16740a7c381029f18140a7c281029f05bc0a7c3d1029f12540a7c45d029f05240a7cb71029f10ac0a7c223029f08340a7c069029f01c40a7c44f029f193c0a7c44b029f1c740a7c187029f053c1bcc26906f31cbc1bcc25b059d064600d819183be0646269819196ce06465b4819184d60646388819189ae06460c8837984460de6321837982920de63da837987a20de6283837981ee0de63028379846e0de613483798f022d720c8c01b0323077c0c8c4d303232d9c0c8cb69032309ac0c8c71103232d640c8c4d703231c840c8cb650323089c0c8c0a30323133c0c8c3a7032304340c8c36703230de40c8c07b0323) (ReplayFast.packedGroup 6 0xf1a0a0c63b02830e440a042af8c760abe1c8830281eb0e4407ac63b055d003e00780f488d7003c2f84319801e11aa065c39101950ba61c882e8856b18ec15a401d803a0c62324c3910c911a263968688887f1cb421f42b98c760ae222fc72b08bd110e39584428d631cb435846958e5a1a52193c72d064d0b7e1c882df8c760b7a3afc63b1ad51d7631d8d6c804f009c6c3475b813e1d6e05184aa827704ec3adc1f304c91d663eb84728eaf0c4c3abcb710eaf21bc5ae4755952e1d561b383e28ea308943a8c22d0ea3008c3a8c06d16e51d36306874d843616aa26bc4d70b011d2633888108e8324cc5b4473392e61cce5578ade8cc319845b7472f8f96228a08dcb7102372a9c37c40f1823603c20c2c73b0309160e33d85838e7a205a187cee9061f23fc77342fd82de0bf60bc8266857f190c2c1425184a22d72007c027001f0c3c007cd8b001f003c15fcd73057f2ef46ba401d8722007600e82bf9a320afe68b82bf857e0bf2321cefd0c87190c77f472d9e8e1cb62158f488e573e84395c3931f3d009e013863b9ac218ee0bd8d62801f361400742fd8c920bf21a7c34f0c7718ec5b24729954a0992330c4ed07f518be0e7862f972e07422fec66116b9012612180488beb2dbc2fac3670a59176602685d9884a045229dcb6f0a770d9c2c744679d4a119e1ac8ea6804312b4010c0210da9105643488a2877314ec56d43b788ce0ede2ec82d885d7129c20a41d3876e074e5ec83b8826f17d409bc1370b21012617580498092074e5b481d396de074e1c981d383a617f619d85fd868e17f616085fd87f617f631785fd94ee17f629685fd8036228a1c9c4d716dd074e17581d39302074e4be81d396ca074e1c981d396ce074e51d81d3944a074e51881d396de074e25c81d389f6074e29681d388ba074e23181d386ce074e1e581d387a6074e17581d3868e074e16081d380be074e2d081d382ba074e14081d382ea074e11281d3845a074e1e081d380d2074e1c081d380da074e0c381d396e6074e01c81d287270f3422e415d87262dc209ec13d02bb050c204404985d601265b7804989ae0126024815d89da0fea024c5fd00930bac024c34700932dbc024cb69009328ec024cb6700930574024c52f00932a5c024c4fd00930124394c4b30e5315cc5b24049818201262178049821e0126273804988c601265b280498b4201260518049940601265b8804981ce01260248ae08bfb2dbc2fec4d70bfb2da42fec2eb0bfb0d1c2fec1750bfb08b42fec06d0bfb08942fec0690bfb01c42fec0c10bfb1ca42fec42f0bfb17f4395c1090e5700d4395cb730e57118c395c08308b91ca62cb87298c5e12e2393c24b0dcd0eb65ae83ad875a1bd2390c57b0de11c6e570871b981a2b7a160c31305811c56309871594061c565b2871589c21c56026870f850e0722385c42f0e17118c385c10f0e17028c07346eb8b42118a366c511053d1ad63f088108c43129431046a7827a0dca352c1a10d4b076418644db89b60d72351c7d7066d1a4624e8b5c8cfb3aec33ecbdb1d710d8e752836386c63a9a33bccff0cef1b3467e46699bfe383a330cda50cc30d546d1464f999a193e0748cce8c873ba4321cbdf1dcd177623385dd8bba0b6231dcea50c7722cc753463796d218de1348637892a18de4f787008c6727ec319c8af05ad0e76774839d9dce0e761d2839d873a2dca310c49f04cd17e602685f88c2f2d7430bca550c2f125430bc4470c2f1f7c37a45d5847612722e8c5d50ba317445ba460f8cba183e791860f854a183e33f860f9d5e183e77986079d823b5a06ec69701b9180e2568603976a054a2fcc42d021105660ac86028bcf1cfc2f3c73104d1175e073810e8ba721fc2e9caa70de1145e5ad851781ce145e14e85178a2e098a2e4c3010b933b742e4cef70b931a142e4c5650b933b642e4cef30c6d17063a18b568b7b27b438045b193da16c65568ae08b5f01342d7c3f30211169e03585a780e62dca2cec42f0b3b10942cec59d15b90d2e1a585088b3b282c5b242c185822dc22bdc76b0af5166e01a859b8216166e00981d08b2f05d42cbca030b2f0d94158415796ae055e454815782ae12222c9c613039d162e334858b8cfa09920b0cb7102c310240b0c6fb02c305841c9416d83ee05b22c2cf630b0b3d942c2c4410b0b1124131457d809a15f61c081c68af71d841344573884a139a2b8c07b0449148e4b785228ad73ea42b5c4db1f4d157623c84ac8a932dc42a4caa50a93187456f4541821e1506270850789de2d92281c0bf0a07188440544e1821e13865c98112874719b41d144df879a119226ac6990d190d3e752834f869e3a9a1a6c34d09ab01e400a44b7940a2da2248c2cd16b90e9e1d384918ce22d62243c86f16b9114e0bc845382de114e29984538702072220ac34b0829111e3cb84478f2209a20c0cb85030306042e444238f8e2da220bcb59082f0c3428243f596b20fd6186849887433ea41d0cfa7074313841d0c4df16e50e7e338839f8cea0e7e1d08b58872331341c8c04f189d0a5e79282979de60a5e33f82979e460a5e14b8391887e0e4622f83919eea0e4634a83919ec60e464dc8f6484c33ba4130cee704c309841c8c8f516e90e367d4838d890e3e9a1becd7506fb06646b9437982ea0de60bd837982ee0de640583798cea)) (q (ReplayFast.packedGroup 6 0x4a670181299c2e04a633281298e2204a667381298e1a04a638981299ee204a673f8129840a04a60bd81299dfa04a65b381298e8204a66c5812982ee04a623c81299b2e04a65ab81299b6204a633d81298af204a62f68129902a04a632d81299c0204a63eb81299c2604a65ad81299c4204a632b81298ca204a6327812986fa04a633181298cbe04a606581299afa04a633781298cce04a615181299b2604a675981299d6204a615c81299b5a04a6765812988da04a62f281298ce604a616e81299bfe04a617381299c1e04a614a81298c9a04a632e8129854a04a675781299d8e04a618081299dc204a676e81298d0e04a677b81298d0a04a65b48129868a04a616881298f8604a614b8129878e04a67b88129868a04a679281299dfa04a677981298cfe04a679181298d2a04a67ba8129865e04a634d812996e204a61af812996ce04a65ab81298cf604a63e98129952e04a67d881298252098608582618d3209863c882618d5e0986254826196ca098624482618c16098613082ad9dda0ab633c82ad9e420ab619382ad9ee60ab622182ad9f560ab615685e38bc63f7a357c75903910f1e76b83c79db20f1e3d48ed2852f3bf414bc301052f3b7414bcef7052f1a1414bcb67052f0f1c14bc43f052f3aec14bceb9052f3c8c14bc67f052f3bc414bc6af052f098414bc8d504c904a61af8129868a04a677e812996ce04a62148129884a04a621581298f2204a65b281299da204a634c8129940604a64998129915204a676b812982520a5a3c8cfcd0f233f7c3464759851e150a3a0cb6f0e832d743a0c2f10e832d7c3a0c1a90e832dc43a0c86f0e831bac5b4472788521c9e2158ada8dd72d7c375c7cb08e106a65b781a983522d9a10ac86f067106ae5af81ab8f9611c20d4c2f103532d7c0d4cbbb035306a40d5cb5d035705dc0d5c1ab042b11e410acb57042b2da410aca97042b1d6410ac473042b1f2c10acb5b042b1f8c10ac2d1042b1d5c10ac29f042b1a2c10ac51505f906a65ae81a9977606a60bd81a982ee06a65ab81a98cf606a623c81a9902a06a654b81a98fae06a65ad81a9952606a63e981a98352085628a82158d160bf20d4cb5d03531f5c0d4cb5b035308540d4c43103531e440d4c7df03531f8c0d4c17703532d5c0d4c179035306a4375c4250dd7106c375c42b0dd72d94375c0e70dd722a4375c29b0dd714cc375cb690dd71d04375c0090dd7280c39341a996ba06a63eb81a996b606a60bc81a9840a06a60d486ea8fa7013c3e9c04d0fa712245b246eb83921bae3458532835306a4375c4910dd71bac240479182de1e4621487918a1e1e462a187918d1618821cbc933072d183e324860f88d2183e18b860f8ebe183e5ad860f9c42183e327860f8ca2183e065860f8cbe183e151860f8cce183e15a860f8f22183e758860f9b5a183e762860f8bca183e76d860f9bfe183e77b860f9c1e183e342860f8c9a183e307843e8f9b1f343e9c2f116dd1f365b387cc8fa3075c57047c996b61f2643487c883831b240e0c1c10d891a8e3518b5a8f9b2eec3e6c17b0f9b2dbc3e6c2fb0f9b2d743e6c1770f9b2d5c3e6c67b0f9b1c0c3e6c4990f9b210c40a45b996ae16e633d85b98c3212222d9c5b30b732f3c2dc47c98fae1e323e2cb5f0f8b1f2c19847c18cf61f0631f86e08f7f05dc5ab45df869e177e2ef8b668dcb0c34372c3f50dcb1b943dfc9a1080d084610d821184221642250c04d0943065c250c4a103951ef60ba83868f77169c11547b996be1ee64348702890f0c4c243c48716e11ede5058ada86732dc419cc31306711ece03c822a826304c45ad47af88561ebe2148ada8f5703143d5c0bf0f571704405453186e214c62988ade8f533b443d4c67d0ac91e9e2258b728e4f09a4393c72715b90bd617a8b56828b280c5b4412596b604965538125828a034a08fc11f02491e8e19687a3887e1e8e79185698cfe15a619585698c863bb217acb5905eb0bd42b4479f95562b723cdc50f0a851126224879a81a7034c5ad479b88821e6e161879b8006098a19ac74306690e5e5b3839791520e5a3cccb690f331cac302479780a2098a3cac42508b915fe120857f849615fa3c8cd950f230df415c478d8de21e360f386f282531b14094c1290dcd1e2e121833a87e7039c1f9c3f302151e262e48b688f0f013c08547858cee2d72201ccff0807100c67e4783862e1d7a3becda50efb1e1c6d1443f9e4a10fe21f877d8d2a1df23c0cebb0f03233c75c43638fbe20521a7c363069f0d3c5ab477d9eea117a3a3c7470efb1d0c3bec625038d184601f86108ee71dcc13447759bea1dd66fb87758fc62d723b9c36f0ee31f7c409476f89a60fea029c053053d1db675d876d91963ae23b5cb5b0ed71f5c37942bd89a60af615e8b6886af01d41abcb5706af1cf41ab476989a619823b3c3d116d11d96434876590de1d965ad87658a1e2dc22d6c4c90b5904ee370813b82761412078c06101e11d8e212845c8aa7154c5ac47618c261d8629c8ada8a7b010429e474f86261d3e1858702898f2dbc263c545098f131c237472d8f461cb60a8874e8e5724e422e448196de1206240846e8d172dbc345c5450d171324237463b90d22d722f8c43d08c517261e8845c878f1cac1e3c72d0b910e4639583918e5a1a2a14bc72b052f1cb414b43038e5a) (ReplayFast.packedGroup 6 0x228c402c86916b9200e12388038c5e200e3e58b688ffb2f343fec0030ffb1ff4401c8a31007091c401c061100709ec401cb6910071f2c401c52d100713242be47fd90d22d723fcc7b916b91e5e13087f88eaf02943abc09f0f2d000e0018b688a0f14cc31740038ada000e2768003979a000e27e800384fa000e54b80038a0e000e5b2800389de000e22680038a82000e0fc800381ce000e0018b5a8a0f141c3abc3330eaf15b43abcbcd0eaf09ec3abc27d0eaf1ff43abc0510eaf006c3abc04d0eaf200c3abc7571145200e3e388038f96200e1e08803845a200e0e88803838e200e03083808ffb13b43fec27b0ffb2a5c3fb47f9809a071a3fbc42f0fef2e4c3fbcadb0fef09843fbca05038d141e2b6850789da141e5e6850789fa141e13e8507952e141e3fb850796d2141e28387f98a821fe607387f996b61fe600187f996ca1fe62128051809a0422001c367000713bc001c4b30007118c001c09f0007098c001c00300a301443fcc3950ff31b543fccb5d0ff31b2c2db45078146141e0fc8507844e141a3fbcb690fef2f343fbc4ed0fef006c3fbc7f30fef2d743fbc86f0fef2dc43fbc7190fef040c3fbcb5b0fef09cc3fbc4fb0fef2a5c3fbc44d0fef2d943fbc5330fef0a7c3fbc599044d1fd61e6845c8fe7228c3f9c7030fe7091c1a347f18856118a3f7c247045d111622284628fdb2a9c56f47eb96b61fae073829c81370f4404dc93301351fa601f81088af715ec0cf433386661fa612387e98eae0b423f2c67b0fcb00fc5ab479b955e2b7226ac4290f350d7e20d83f683a70d7c0e9cb6f03a71c640e9c2f703a50d7e0ba835f8a660d7e02681ca8627280c2e941d396de074e264852c820f091c083c175020f1234083c533020f1c64083c10703a72d740e9c86f03a72dc40e9c31306b9048e5b881238d36048e1af84d482332d9c08cc1190247048c0e945d38726174a3eec78b16bd1da63b48b6e8927124c5b7457b801215ea3eac5330fab067c37847d38f8e2da23e6c3b10dc11f0625285328f5721a45ad47218e422d6a3d4c2470f53090c198476387260fea3b0ced30ec319f476842378c0a08de11b855a8ebf0f44302475d80ae0a723acc39307f51d065b7874189a60fea392c2c106811c5e12381ce8bf71f2c5b445978952071a2bac2470aeb1f2c19d4573809a15ce2ba8b64866f2ab419b410d952e0436086848082db05b41d7410d96de043617b810c8aab1d645ad43ed8b8a0fb606683ed81720fb607383ed87d2042a13cc5470e2d043654b810d90020436403810d9012043654a810d96de04362cb810d96be04363a0810d87fa04362aa810d821a09e62b982798eba09e60668279817209e613c83ed85a20fb62fd83ed82060fb65b283ed96b60fb621283ed809a0fb622d83f284f32a5c13cc59704f32d7c13cc74104f30ff413cc10d04f3200413cc80704f3202413cca9504f32dbc13cc55504f315cc13cc75d04f302e413cc0cd04f309e41f6c88f07db091c1f6c4d307db2d9c1f6c48907db071c1f6c1d107db184c1f6c0b107db14cc1f6c19f07db2d6c1f6c6f107db2b241f6cacb07db2a9c1f6c3ed0e4b2dc4392c3e90e491d7654b875d8b2e1d765af875d8e821d761fe875d96de1d762ca875d96ca1d762fd875d848e1d763ae875f89a62d9a3aec3fd0ebb2dbc3aec8090ebb201c3aeca970ebb12243aec4cf0ebb05d43aec27f0ebb071c3aec1d10ebb03bc3aec06304cd17ee1c985fb857a17ea2b9c3930ae72d7c2b9c4d30ae72da42b9cb670ae71f2c2b9ca050ae718342b9c26b0ae724cc2b9c76316c91556269855596ce15565ac855581821556256855580f6155636a8555814e15562b985558aaa1d765b2875d8aea171608485c58226171606d83e88aeb013c2bac03f0aeb15d42c8455596b2155606085558daa1556053855586ce15565af855596b61556081855596b615565ac85558182155636a855596ba15562db85558b8a155636b85558aaa1d76132875d87d21d76557875d821e1d6634e85c68e832dbc3a0c7110e832d643a0c2f90e83006c1f146ed8a661bb624481d08d5f095c1d74639807e18e62ba86388d031bb425645978b2e1a065b7868185da1e2a2cbc8950b2f1a042cbcb6f0b2f0bb42cbc3fd0b2f2da42cbc5970d5f1814357c26b0d5f0af4357cb650d5f109422e468196de1a06176868187260ff2305c2bd16c917ee5b485e3940618122e9c2bd0c09110e2698b66862b26d418a442797ba109a155c4430555009e0138d9c8a53009c6cd401d803a1d7211ccc0f04710dae01d836a891b1f2c2fd41b183622da209fc13f16b1122601f87d2868b1f045ac431781821eaa156c48d16bd0a5e2e98b5a84ef0bec294426b872609da130ca970ec103460bd80d0832306445b442058e9609aa0fcc52d03f3028c23141a9940a2da2094ca310929003e0078129977604a6340812982f604a654a880a801f2eec007c17b001f003c094c66b02532054094c7e116b9003e5b7800f96ba003e178800f96be003e0d4800f96e2003e437800f8826003e723800f9776003e3ba800f9c0e003e10b800f9b7a003e0fc800f9b46003e00781298d4204a63e681299a8204a600e81298eba04a6013812985f604a668b81298cee04a6324812988d204a618b81298ebe04a66c181299b3a04a66da81298bde))) (q (q (ReplayFast.packedGroup 6 0x1c12022c9a7061900e65ad80398a660a7a001c4ed00072a5c001c00300732b6c01cc039008b28145b44039952e00e62768039800600e656d8039807201165b2804594062da201cc003007300e4022c05b008b2d6c022c261008b091c022c4fb008b090c022c2d103a500e6001803984f600e601c80458f2e2d9201cc4ed0073000c01cca9700732b6c01cca0316d1000e01c800389da000e217800396d2000e02d800396b6000e0018045979a0116139804584f6011627e804584fa011654b8045808a01463e5805189ee0146502805180a2041e08781078212041e5b2810781ce041e070810781be041e083829d86660a76316829d88ba0a76231829d8c1a0a7601d829d84d60a7621d829d8a5e1d42083c1b5053d011601c8045885e01165b4804580b601165ad8045979a011627e804584fa0116022810780a2041e087810796ca041e0738107981a041e22e810784d607e2022cb69008b00e4022c4ed008b10bc022c05b008b2d6c022c4fd008b09f4022ca97008b0144022c10f008b0db4022cb65008b039c022cb57008b1c6c022c977008b25bc022c005008b1164022c265008b2dc4022caa3008b0114083c88f020f2d74083c66d020f2dc4083c4fd020f2a5c083c7e1020f205c083c61b020f2be4083ca4d020f155c083c44908c501162768045885e011627e804580b601165ad804584fa011601c8045821e0116073804588b201165b8804596d20116028804596ca01164bb804592de0116002804584ca011654b80458e360116606804582120116023804581be011613d8045848e01162cd80458f8e01165e680458e560116093804588ba011623180458106011602281079122041e1a381078ea2041e5ae81078726041e18681078fc2041e3808107965a1022022c51b16b900e62768039885e00e65b4803980b600e65ad8039979a00e613d803989fa00e613e803989f600e654b8039889a00e635b8039808a00e601c810796ca041e07e810781ce041e22c810796e2041e14e8107824e041e17a8107848e041e3e38107820e074214ec7cb053b281414ec8a3053b2b8414ec29d08b9041e1478107820e1fca17ac71105eb0cc417ac243068d0a7659e829d87a20dfa01cc045007313b401ccb6900732a5c01cc42b0073016c01ccb5b00732f3401cc27b007313f401cc27d007313ec01cc039053b121c14ec7cb053b0c94451404589da01165b48045952e0116215804580b601165ad8045979a011613d804584fa011627d8045808a0a765ae829d90e20a7601c829d8f960a76502829d91460a76168829d8e220a765ac829d80920a763af845c8073113401ccb6500732d7401cc87100730ccc01cc42b00730a7401cc7c70073228c01cc2d100731c4401ccb590073008401c429d889a0a765b2829d86660a76283829d8c5e0a760ca829d89920a72158c20516ad0a76215829d88ba0a763f8829d87960a761e9829d80be1d42022c4ed008b2da4022ca97008b1134022cb65008b016c022cb5b008b09cc022c27b008b13ec022c2a1008b0a74022c371008b13dc022cae1008b1b04022c613008b27b4022c533008b0024022c269008b0ac4022c1c7008b011417acb5705eb19d417ac4a316b90ac65b482b1952e0ac65e682b184f60ac60d682b1848e0ac65ae82b185620bd61d382f588020bd625182f4864b1c4409341ff88b2039a02dcb6900b7016c0ffcb6503ff13b40ffcbcd03ff13f40ffc27d03ff2a5c0ffc44d03ff280c0ffc4ef03ff12cc0ffc10f03ff2b840ffc97703ff25bc0ffcaad03ff049c0ffc36d03ff2d5c0ffc67b03ff07fc192cb5d064b1f5c192c30d064b205c192c409064b1c14192c25d0c3507fe4348b5c824f1b54093c75708c5016e001805b979a016e13e805b873e016e02d81278b2a049e192812783fe14b2028c42f00a1016e02d8127881a049e123812784860b4202dcb6900b70e7c02dc4ed00b72f3402dc27b00b709f402dc4fb00b72a5c02dc5fb00b71c4402dcb5900b7016c093c021024f049c213c40d084f0b44213c039084f1174213c049084f28143af440d90d22d7201cc62f00732da401cc3470073089c01cc45d007301dc01cc05f0073012401cc3cb00730f4c01cc3d100732dcc01cc605007300e41584127873e049e54b812789da049e2fd81278e22049e13e8127979a049e13d812789fa049e2158127884e049e206812784c2049e502812796ba049e0938733838e1cce3eb873390d21cce382873388121cce022873384ba1cce5ab873387d61cce33a84a280b72d6402dca9700b71f2c02dc7c700b718bc02dc22d00b708bc02dc4c900b7089c02dc6d500b7008402dc05b0e6701c4399c1870e670f2c399c44b0e671174399cb710e6710ac3f645fb84f617ee13e85fa873f13b41cfcbcd073f09ec1cfc27d073f2a5c1cfc803073f0ccc1cfc39f0e672da42fdc7f700a10e7e5b4839f89da0e7e3fc839f84f60e7e5e6839f8ffa0e7e401839f85820e7e451839f86660e7e2fd839f89f60e7e54b839f8f960e7e3e3839f8e660e7e3cb839f845a0e7e117839f88560e7e4bd839f89920e7e03d839f873e2016231880588ba201602f8805879620161e98805830e20160348805882e2d72401cb5d100721a43f945fb96ba17ee43485fb914617ee12385fb8bf618ba3fec27b0ffb1ff4401c803100b) (ReplayFast.packedGroup 6 0x8f60c7823d83b608f2157ced1055f2d94157cce7055f362c157c64f055f0df415744e189c2216606d85ae90af2d7c42bc8770e05215601a8855832a0722429caa70e3521465af885185e60cea427c035109f0384089473396ce1cce33687328af30a8c2bc405980b2098a2bcc2950af30ae42bcc57905cd0c16358830588d20c16182884f9a32213633b80ca8cff19fc3f6484b85460ae220ec41d16d121262368849854a212616e88499056212617388499d8e212614a88488e53155c394c6f90e532bec39448499dc2211e18088479dba211e1e388459dee2112190c32116e521160008466907b001c13346798cf220a2126c5c7049b09343b5483b8cce206241ccda51073111c6d1446b96ca11ae768846b8bb611ae76d846a8f4f113c3d348378bca20b23fbc6670fef0a943fbc8190fed0ffe5ae83ff90d20ffa41ac24b0d9120ce06582a290631cc43b847c9833e1f22417c2a510551fde415839080ab015467e478386221e0e2f28783905a1e0e70787838c9a1e0e18e87838cce1e0e40c878387221e0e4158783854a1dd632e8e468af311b416e43a7874e15e617d8b6e8ad3184c3024235860208d676e8235878e08d677882358ad208d677682358fda08d633c82358d2a08d641482359eea08d619382359ee60aaa105c20b046b08d40e042ab9f620aaa0eeca7303bb07742bcc1e50df10d3e1a785788e1f0d3c3fb43c7869e0f1a358cd410f05183e3ba860f9a82183e1a7860f8e1e183a0a0c775028335040a0c34f028103d66a080f485473504151400b869e002a2b2c34f0ac91a26387868886030d3c18046a18e1e1ac232dc34f0cb50b7e6a082df8eea0b7a16ec77505b90c6618c86a18eea1a8234fc7750d3f0c6434f482d8eea37fa415c34f1d5d20a63878f20804f009c6da401d803a360a410c0271b6d207e3ba8e0090371dd47014819869e3ac2402c34f1d651fb63878f228f471c3c79245ff803a36022efc9330bbf282436945a5952e16962768812883b3ec409144059d7610164698eb880a72d6c029c4e900a713ac029c13100a714cc029c05304c50d4e20e835280ab33fc3f6401796ae005e02a801686a70d4c202456382ee071a21fc3e3087f035c296403d807a2d7a21dc0b90bfd0e4638783919d960e4676383919dc20e4677a83918d0a0e460008391887e0e461c8843b9e4610ee3b0843a8a53121c23f450b83ea09921dbca330a150abe18c82af803a0abe01382af869e0abe6a082af8eea0abe6da82af8bde0abe70182af9c2e0abe32482af88d20abe3c182af9b060abe6cb82af9b620abe2f682af9c020abe70982af8cae0abe33182af8cde0abe75982af9afa0abe6c982af9b5a0abe2f282af9bfe0abe70782af8ca60abe32f82af8cce0abe75882af8cfa0abe35082af8cca0abe00582af8d5a0abe5ab82af81960abe15182af85720abe23682af85ba0abe2b182af8cba0abe15282af9d5e0abe76382af9db60abe77b82af80020abe23382af9dae0abe76082af86020abe2ed82af852a0abe1db82ae88d73b04235ced708cf1c3c233cef30f450c6601383198632119e5ae846788d6119e3be8dbc804f0074013c02708cf3604233c4670a530df45ad4467803a119e01384679b02119e29484678b4a362a1a7c5df069f2d941a7c34f08cf119c5b343199b6a0c62401c7450ffb2a4c40547f98a96089a3bdc8af0b2119a60e3866982e618821e4c77b0793013c0e342c787920b1e1e78b72803b350400e4015858e00522bcc70f0af31dd42bcce070af336b42bcc2e30af338042bcce130af319442bcc65f0af3199c2bcceb10af30e442bcceaf0af30a942bcc65d0af311b42bcc64d0af30b8433444678af2119e2338b568e931f5c3a4434d869a2d5a3fbc70f0fef3b2c3fbcedf0fef1a1c3fbc7750fef381c3fbc3910fef3bd43fbceaf0fef1a143fbc2a50fef10fc3fbc65d0fef3c8c3fbc64d0fef19fc3fbce0f0fef3bc43fbcdff0fef3b6c3fbc5e50fef3b143fbcdad0fef3aec3fbcda50fef368c3fbc24b088d14065ac8501817e14023f9c7db10210cfe160833f90d20cfa2dccb570b731cf42dc47f196ba1fc63eb87f1861a10223f6c6d716b919f6765867d9dbe19f6770867d9da219f633e8ec48f2f384c328476f8ede2dba3afc4d307f51cce454861e8b1f163c5b744db89b62dc22c7c3c10b1f13242c7470f9e3e1c3e3b38f1c8123130c04846e58c261b962548ada8ceb031433ac6750b291a4604b869181ce042a316c00304fd17ee1c9853a8a5f1f2c45144438c7e110a1d1cb59074703141d144fb96b613ee0738130808b2d64022c6e1008b011424c44b581de12d611284b5816212d227bc10d1145121e5018487809a2d9223dc24708f71f1c19d444984861ef221dcec1087719fc21dcedd1de10f461e8845c885f0c2c34844278f8e228a206c0fb0e1d0eb63f0826486130c2423d433796b60cde103833680070eb4001c003081b090c5af43ad80060eb65e6833a873f10ac1cfc97d073f2d943fa432596d20c9624283258c0a0c96596832594660eb217ac36708110a762838b6484fb28140c8425b8c5e2d9212bc25b04af095c37a427b96b209ee3e486e484e72d6c139c2a104e72f3c14d425d88221112093c127021d074e0208b64820f151c296405b96ba016e434805b8fae016e2db805184ba)) (q (ReplayFast.packedGroup 6 0x1ede3ed87b788561ede21487b788361ede21287b796ca1ede3db887190e221ce2a288738a8e21ce255887390d621ce5ad887390e621d654b887589de2da2439cb6f10e70fec439c76f10e70af4439c4cf10e72da4439cb6710e714cc439c3c7039521c61f18871952e21c62778b6890d72dbc435c25d10d71f6c435c36710d716dc435cb5d10d7047c435c6df0f711ede5b787b78f6e21ae1fe886b872621ae15e860c8fb70bec5b745e38662178e16885e38d6e178e29585e38212178e3f485e38366178e5ab85e38922178e3a1881284bf2d6c12fc0db04bf2d6c12fc26704bf14cc12f44cd8726133626685e396ce178e2f18b6886af03141ab468180f61a02159cb6f0567000c159ca9705670bec159c7d705670acc394467f952e19fe5b7867f8e5219fe33f83a88b8714442e1475b82161d6e3ad810883932dbc0e4c01b0a5903960e380e58392039607285328fb312a40e5450b96e2142e3ec850b8fb6142e24a850a90cf1064433c7d710cb043440b470f952e1c3e001880a89eb2da427acb7109eb0d8c27ac80b09eb205427ac49509eb09a427aca9509eb1f8427ac82d09eb13d4387c30f0e1f104c387ced30e1f1c3c723425f84be09ca394ca970e53000c34d467d96de19f627483fa8ccf000c40842b9857211b2325cb710c970b0c394460784860f12233c6130c950f561ea84678d32119e33e84679d8e119e76d84679dee119e00084678cce119e30384668bc724cc2f1481d903a2b82431ca090ba5177e2ef8b6890c3173c08546078f02181a42ec17b10bb05d44054845818a2116060880a8e671ccc40945c385fa192a281c0c50a070304281435780ea0d5e2e1835683cb10ac0f2c96f03cb1e240f2c7e903c920f63b2835c87ef1d5c087435b86b60fda0d7c1af038d17e62fc883d86ea0e3a41ac7c3106b21ac168483382f620ce0ba88148d2b05ec34ac175083119fe062867f874e19fe5ff867f8fd22d5a2e8c6130ba31d9c30240eb96ae03ae2e880ea8bdf17bc33fcef10cff3dd433fc67f0d2920b649985e080ef01dc0b2c46302cb11740b2c08302cb017c5b941179266045e08b816582ca18da415c80b1057205c415c0c1105705d4415c25104fd14d629a8b5a8abf0cc42afc10d0abd20a600b86c8835f06bc0e848218e7a124a406cb57101b237c406c8e3101b27bc406c269101b186c406c80d1043059416d481f82f6207e39e81c69037091c30246cf8d9e2d922c3c7df102908563b28214802f09042c34015802e005240cc2470f3120163eb88058f72201640882b38dd20aca1d1c3a30d691fb602681088e672ffc408469b8fae20420f2c73316ad050e0a181e48b0f096430d44b593e620d20f2c1e504c906be0d784b4883b0f04325414b83622dc200bc01702a500b6034802d845e00b6016814a865f0dc4197c76515b90cae20e832e8247048c197419383260cba15fc69b065d0aae2c382ab86560aae34a82ab9eea0aae15f82aa8f472da43d1c2690f4712542de461f8c7e12b209bc1370c3d1e0e41e84468e5b1edc5b246e78ece1172350cdb105c91a266be801c864f151c1f142bf9ee60afe15f83268cf30cc433cc8a30cf30b041a345b3890e071a053c0a70a5913ee2a284fb8a8e13ea1e3c03f10650c0618083c6864316cc190c35d0643017c190445f8f960cc2194c243068d0c0e77983038b0e0c0e196830386560c0e22f83039eea0c0e18182bf8cf20afe15f832888bf1a2422f45ef8d42117a194c32910510b9641082e4804f009c2f746cd904217ba00ec01d1b3117fe00e8d96856b17fc6cb42a385460ad2196c32d0f450cae19587ec85530aa440242a7854e2062172c2e5103517be2f7881a85c70b8c40f45ed8bda207a08fcb59023f047c36a423984722da21b5c76706d519ae3668b6880fb01f45ac4107820e2dba1d1c66b07450cde0fe833688eb05ec39643d782f611d21d9ca9707650f263b383d68087091c1e440178086005a2d9c5b316e109de13b8b588d9b27e4366ca310c091abe6d286af83da368a342cedf0d0b19f476942e185c220b203ec07d095919be5b8866f954e19be357811a8ccf0f54333c2690ccf1b9c34c45e58d0a1e8a152c66f100908d632f82358cce08d640c8235862208d62f28235905a08d670782358c9a08d632e8235854a08d641582359d8e08d618c82358cb208d632d82359d9608d633982358f0608d611a86cd8d321b3614a86cd9f521b367d386cd85ce1b3652c86bd85ba1af641c846c8cd33b5c42245dd8bba2d5a0c0c173030319a40c0c621030104ae09586bc8d0f2d6c343c5330d0f1b3413346439b5a190e42e88488b5f184c0e344e1838e138631784e1894e15ea05ac5af016b013405ac4e1016b02d41f940c38186039a000c68700030004321c6431de916be04485af811616be06185ae87cb0f945af485f8e6a0d8a424cb5d1093391c424c83910931974424485d90ba1932373c30f072115e60658578837706ec112434f9dd20d3a358c5af16c911a623486b08d9f1b9c367cbf90d9d20ce5ab8099809a02660278099890e026604c8b64857320cc15c485d906e383a25fc075097d216e03a856382ee158e01f856389a2158e25a81d089a300fc2b141cb8392072e5dc81ca89971344265c4cb0a6521660e48859838e21660bc85328ee3077c3b8423d847e) (q (ReplayFast.packedGroup 6 0x1c3c03ec81300fb211403ec7e500fb1a0c03ec7df00fb01f412cc64b04b32d9c12cc205092905ae5b8816b82f605ae39c816b8e9605ae116816b839e05ae112816b892a05ae011816b831e05ae39b855681db2da4076c02d01db2dc4076c7cb01db0b44076c86f16b902ce21480b3884a02ce5b280b389de2da2057ce07015f2d74057ce47015f20e4057c65f015f36b4057c83b015f20dc057ce0f015f1934057c65d015f20bc057c77107a9015e21580578852015e212872c806700b4019c7db006700cc02bc057015f2dbc057c4c9015f2d6c057c4cf015f14cc057c4d3015f2da4057c3e3015f118c057c45d015f061c057c367015f028c057c083015f072c057c047015f0134057c3c9015f0f6c057c4e505a9015e3ed83fa80a73d8c029c3151ec900ce5ad803396de00ce2158033884a00ce5b280338066014e1c9805389a6014e2648053857a014e5b4805396ce014e30680539406014e1898053848e014e31c80e480671f6c1fd402d80a600b6309802d805a00ce02b803384c200ce215803388ba00ce3b38033815e00ce1c98032815f02bc059cb6f0167015c059c00301672a5c059c02d01671f6c059c52d016700f4059c2cf01672d74059c79d075102be5b780af80a602be02b80af84c202be21580af805a02be54b80af862e02be00180af8c2602be5ad80af89e602be2f180af8f8e2da202bc02d00af014c02bc61300af1f6c02bc3fb00af015c057c393015f1174057c767006718a45b4402d96de00b612e802d80a600b6019802d84c200b6215802d8be200b6255802d952e00b6001802d8fb600b629c802d816600b622e802d8c2600b6570802d83ae00b6231802d810600b612f802d8ada00b601680af8c3e2d72016c613005b2b84016c767005b0e4c016c701005b08ec016cb3f005b1814016c247005b0734016cb5b005b09bc016cac1005b216c016c51f005b2d5c016cb6f005b1324016c533005b184c016cae1005b1d9c016c393005b1c04016c23b005b2cfc016cb69005b1814016c7c3005b091c016c4d3005b2d9c016c371005b1574016c48d005b10d4016cb65005b013c016c047005b00d4016c8a9005b0f24016c6c9005b0f74016c16b005b12c4016c4af005b02bc016c0ed005b136c016c321005b299c016c74f005b00b412cc2590b7d097e5b7825f84ba097e029825f8066097e130825f8856097e2f8825f8956097e309825f952e097e29c825f95c2097e1b8825f88c6097e059825f8006097e3ed825f8a5a097e2a2825f8b42097e5ae825f8c3e097e5ad825f8a66097e27c825f8922097e1d388108067014c019c61300672dbc019c25d00671f6c019c3e300670fec019c32700671dbc019c36700670e4c019c0b1006712ac019cb6900672d9c019c1870067097c019c46300671174019c7890067020c019c81b006709cc019c86b006716dc019c35f0067180c019c383006700cc169c07505a72d94169c3c905a722ac169c3db05a70da4169427396de09ce1f182738b3209ce2d08273810609ce3b7827396ce09ce5b4827387f609ce058827389f609ce42d827386be09ce5ab8273870609ce1b5827383aa1d6a12fcb6f04bf1f6c12fc3fb04bf1dbc12fcb6704bf0f8c12fc25d04bf0c9c12fc4ab04bf014c12fc0b104bf184c12fc42b04bf10a412fc41b04bf109412fcadd04bf21ac12fcb6504bf0dc412fcb5b04bf0af412fc63904bf13ec12fc5c504bf006c3a74187839a061e3e5818790c6061e1f785c880af2dbc02bc7db00af0f8c02bcb5d00af097402bc32700af12ac02bc54500af0d9c02bc3fb00af106c02bc42500af0fa402bc86b00af2d9402bcb5b00af039c02bc18700af097c02bc53300af145402bc27300af0a6402bc47d00af015c266c7e3099b1d3c266c409099b1b7c36a41878fa61332029cb6f00a7061c029ca9700a7000c029c0530e17187c5ae455d8432157230fc7db1009014e5b7805384ba014e3db80538be2014e255805388ba014e3b380538fb6014e5ad805380a6187e1c9861f8992187e269861f899e187e0e6861f96d2187e5b3861f8a66187e0e5861f809e187e026861f807e187e1e3861f890e187e5b2861f96ae187e40c861f92de187e454861f839e187e0bd861f8432187e30f813680a72d6c029cb6f00a7061c029c00300a72a5c029c25d00a71edc029c5f100a712ac029c45d00a7118c029c7db00a714b4029c54500a71684029c59900a72d74029c0530e171d34385cb690e1720c4385c4f90e17006c385c3790e171134385c7a90e170d940e344f9800613e654b84f98fd213e638584f996ae13e627c87338a661cce166873290632dbc418c4b310632b6c418cb651063121c418c0b510632164418c01b0f511d363b3874d8fb61d365b7874d896e1d36418874d96d21d363e2874d8f961d3600d874d8e9a21c60848871902621c60da8490839b0e4c306418796de061e12e81878f6e061e2f881878956061e22e81878ece061e2318187889e061e04181878fb6061e1f1818787f6061e3b781878d16061e1b381878b42061e2cc81878726061e26781878c1a061e438818790d6061e2db8187807a061e1af81878c06061e12381878432061e034818780e2061e03a8187830e07361b581cc90e32d6c438c53310e313ec438c1cb10e30d7c438c03f06d51ede5b787b784ba) (ReplayFast.packedGroup 6 0x17b415ccd7d0573364c15ccdad057320dc15cce150573194415cc6530573387c15cce1105730b7415cc64f05710c864bb8b6484632d9c118c3cd04610c56174831588d20c562ff83159b620c562f683159c260c5632883158cbe0c5641d83159afa0c566c983159b5a0c5641b83159c1e0c5632683158cba0c5641783159d8e0c5601383159c2e0c5632a83158cc60c56152831586320c5633283158cb60c5676583158ce60c560de8315908e0c563c2857885ab028c23742d38d4e1412161c73b0e8d041608282c390ba0b0e12182c380be0ace2cd875084e7152c139cb710a9d09be299826f81e209be090835c84bf13b45b7425996d2096631b825993f61c02106c07b045507de1fb846283cb2d940f2c5210d9d0716295883c837f06fc0e2c1d716a9070e2278462837b3b2c342416b885205ae2a5846282b30e5c5b34117822e2d72093c02d16bd045e3a4811796b2045e1d3869a81db2b1c076c6f501db077c076c5b50e01035e0bd80d795b6035e13080d78ef2071a05ac70f10550266161846280fb133c03ec4c90b85014e299805385fa10d2019c2fb16dd00b65b4802d806600b6016805396e2014e3e38053881e2d72019cb690067014c019c02d00672dc4019c03300fb1f6c03ec85700fb01f404ccb5d01330acc1f1407d96de01f6269807d96ce01f65b8807d90ee01f6553807d86ce01f625d807d875e01f6526807d94aa01f65ae807d8b6e01f63eb807d8dbe01f60fb807d8a0201f65ab807d840a01f630d807d82b201f6433807d907e01f6341813280a700b4029cb7100a700cc029c7db00a7215c029c3e500a714b4029cb6f00a70d9c029c01b00a72dc4029c4bb00a72954029c4bf00a72d5c029ca4d00a7186c029ca7300a72dbc029c3fb00a70ff4029c70f00a70834029c84500a71c9c029c67b00a70e640934033805a00ce5b880338066014e123805385a2014e4378b5c806701f4019c099006700cc029c053016b2dbc05ac4c9016b134c05ac393016b1f6c05ac85b016b2d5c05a40af972e02ba061c7390187128c061c10d06c502d65b380b596d202d610280b58c2602d601680b596e202d63ed80b596de02d61f180b5952e02d613080b58a7202d639380b595c202d638f80b58b9202d638080b5949a02d624a80b5967a02d630d80b5850202d638180b58e1e02d642280b5870202d635b80b58d0202d60f28b6481332dbc04cc367013300cc04cc053013302c404ccb5b0133132404cc5330133134c04ccefd01332d9c04ccfb101332da404cc393013336f404cc37d013301f404ccd8b01330ad404cc6cd01331a7c04cc6130133193c04cce21013300b404ccb7101331f6c04ccf71013339fc04ccfdf01332d7404cce47013321bc04cc51b0133196404cc2d10133006c04cc65b0133091c04ccce70133216c04cc2e901330c1404ccb57013335f404cc2050133364c04cc5fd013336cc04ccdad013317b404cc8370133386404cce150133195404cc6510133198c04cc65f01330a9404cc83b01333b2c04cc6730133026405ac17b016b06e405ac16f016b05d405ac219016b0bf405ac453016b188405ac28d016b2d9405acfcd016b20b405ac123016b293405ac4f5016b058405ac0c50c050266269809996ce02665b4809996ae02661028099848e02665ae809990de02661c980998c5e026621a809996ca02660278099857a02664548099905a02660e08099813202d652680b594aa02d630b80b58c3602d611780b580f604da029c7db00a714b4029c05316d102ce08480b38186042a029cdbd00a72d6c029c37d00a701f4029cd8b00a70ad4029c6cd00a71a7c029c03300a7193c029ce2100a700b4029c2bf00a72dc4029c7db00a739fc029cb6f00a72d74029ce4700a721bc029c51b00a71964029c2d100a7006c029c65b00a7091c029c4bf00a7339c029cb5700a70ba4029c30500a735f4029cd9300a736cc029c5ed00a73864029c65500a7198c029c2a500a502be229850680a72d74029c86f00a72dbc029c36700a7184c029cdbd00a73dc4029cfdf00a70fec029c3fd00a7000c029c26100a714e4029c72700a71c7c029ce0700a73f34029c46300a707e4029ce1300a71a34029c75b00a702d4029c65100a706e4029cfb100a72d94029ced100a718c4029c97700a71ab4029cb6700a73bf4029c053015f0814057407d96de01f603e80b396d2061a03ec03300fb06f403ec1c300fb1f6c03ec22500fb14b403ec1c500fb2d6c03ecb6900fb1f2c03ec7db00fb2dbc03ec7c500fb0b4403ec01b00fb09e403ec0b500fb171403ec35716c900ce5ad8033805a00ce5b880338fb600ce5b78033806601f654b807d80fa02ce1c980b381ae02ce26980b3899202ce5b480b396ce02ce0c380b3816603b629980ed8f1203b60e580ed809e03b602680ed807e03b624380ed878e03b65b280ed96ae03b640d80ed8e0203b64b780ed915203b610280ed839e03b652680ed82f603b610c80ed826e03b631f80ed895a03b606280ed822e0d8203ec7db00fb14b403ecb6900fb00cc03eca9700fb02cc03ec0ed00fb2d6c03ecb5d00fb2dbc03ec46300fb0d9c03ec00300fb2a5c03ec02d00fb2dc403ec7db00fb21bc03ec51b00fb0e8c03ec2d100fb006c03ec24700fb12fc03ec75b00fb215403ecb5700fb011c03ec16b00fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a42ce42bb85762dc20e2c86f038912d625a8b648adb20b45b4440f89e6103a2afc83516bd0c9e1938b6e882b13cc20a44db89b62dba29dca970a7514c621585308abb2d742aecb5b0abb2da42aecc0b0abb29ec2aecb650abb15741f8c3f116bd15760bd855d8ef2157612183878c260e1a2a7c73f0a9f179c2a7c23b0d45151e12485d48a6f0b0429bc86f068507b60bd81c683c307b40f04521861a058228fc0370a3f038408545158c26145650284488a13184c2d94155901605560aa88108a032d94280c04d08a50e9e33883a7874e2d6227dc003101d07860f0878280a3014420444b1875212c6258869a866f0cdc2f344f98cf6106227ac4ef07dd13ce3e38b6889cb14cc3e4402d805a2dba019c03307f500b6179802c83ef10a40fbc4eb03ed137e54b846e85a72684169cb5705a70ec4169c58b05a5136e29684db979a11ba266c96f099b0e54266c4070fe5130e30885c0897f2d6425fc6450f990dee1bd8b5a89772a9425dc96f15b912e6313880a89631b64258c05b0bcd12be5af84af85e20f0a1a7cb6f069f000c1a740a38146118a242c443090b01ec242c63d044911f621284de80c318bc030cda300c3018423ec6af0af903d667380f58c9e03d221ece47087b2d7421ec839087b009c21ece17087b195421ec663087b0a9421ec319087b196421ec65b087b3b2c21ec673087b362c21ec37d087b364c21ec84b0c85108e0018e068737063c1cdc4cb073714cc1cdc50907370eec1cdc39b0b4d0fde1ea869883cb0e540f243e581be042a1eec2e907bb11a41eecd7d07bb364c1eec31107bb212c1eec84d16b90f6e32f8e4687ab3b241eacec107ab3b7c334431d856a0c76174831d88d20c766be831d9b260c766d9831d85ca0c7670b831d8caa0c76171831d9c260c76328831d863e0c76152831d906e0c76707831d8c9a0c7618e83d58eea1fda050c04701430914050c07301430f3c05043d1806a0f460ca81ca875f130c2eb43a596ce0e961e683a5869214221d0cedd07433b6c1d0c7611d810c0e2b28302872f12541cbca710c650dae1d283a086d32bec204434f96de0d3e17b876e860b0d9c1f1429d89920a76189829c843f12a410fcb65043f2da410fc4290e550846254821196ca08465b4821194760846499856880fb090c03e406589d20196299806586ce019627580658c26019629b8065895201962928065893e0196310806596d201965b280658502019631580658ad201961bf8065842201965b880658472019652a806596ce01961db806585fa019612180658c6201960328b5884230c2c27d406596d201963108065893e019617e8065883e01961168065844a01960278065807e01963f2806580ca084603d82118422087e14f821f8c2e180200bc04d002f2d9400bc03f002f2d5c00bc8a9002f1f9400bc489002f013c00bcb6f002f000c00bc2f7002f1d0400bc3fb002f0e4c00bc2bd002f163400bc5e1002f2da400bc017043f121c36441f18972049a048cb6f01230fec048c2f101232dbc048c09103e30fec0f8ce4703e30da40f8cb5703e301340f8c74303e319ec0f8c04f03e312240f8c64f03e30df40f8c43903e30bdc0f8cb5703e32d940f8c63d03e31d0c0f8c67b03e316440f8c8af03e322cc0f8ced103e339fc0f8c77d03e319dc0f8c64903e300b40f8cd1703e311a40f8c68903e31a840f8c69f03e3381c0f8ce1703e319940f8c65b03e31d0c0f8c67b03e310640f8ce2103e319540f8c66303e30a940f8c6ad03e320540f8c7e103e3217c0f8c80b03e336c40f8cd7d03e33bfc0f8cb6503e318f40f8cb6903e33ec40f8c48703e31f1c0f8c38d03e310040f8c55f03e3103c0f8c2d103e3339c0f8c7b503e3064c0f8c84303e33dc40f8c0cb03e3087c0f8c3b703e31bbc0f8c84b03e314240f8cd9503e31d9c0f8c48503e309040f8c24903e31b3c0f8c77f03e32b5c0f8c39503e3362c0f8c79103e307c4182c34f0d3102461b4809196ae02463a180918cf6024631e80918efa024633b80918c92024621880918c9e02461be8091887202461b58091872e024638880918186024643380919cfe0246016809199ce02462e2809187da02467b880919c42024668b8091860a024606580919c0e02464018091902a024640580918d1202466be80919096024618c80918fc2024635080919b6202466ca80919c2e02466d680918caa024617180918646024670980918cb602463288091863e0246152809187a202465b4809187060246237809184ba02463e38091871a02461d7809196ca024676880919c8e02462af8091881e024616880919dfe024650180918d5a024632f80918f6a02460c980918a5602464218091907602461db80918dde02460de80918f02024604883d580020f5676283d59db60f5677b83d58bca0f567d883d5890a0f5612083d58d9e0f5656b83d5872a0f563c883d583e20f5634c83d59dd217ba1e8c80b07a32d9c1e8cb69075f1f1c1d7ca3b075f157c3da43978c0e0e5e1788b6e870710941c1c3cd08b902463b3809187a2024623080918b3202421b5cb6f06d70fec1b5c2f106d7108c198436996de0da62188369807e0da605b836987f60da6388836996d20da617882ac86c318fc3df435d8e86205215dc43d05750d5e2a3846e8573192415cc469057317fc15ccdb10573) (ReplayFast.packedGroup 6 0x16e08d805b8b6e016e02d81338bf604ce2de826882372dbc08dc2fb02370e9c08dc0c502372a5c08dc32702371b8c08dca970237058c08dcb6702372dbc08dc2fb02370ff408dc55302370e4c08dc56d0d61034e5ad80d396e2034e43f80d3954e034e14b80d381a6046e2f9811b823604ce0fa8133826620520b1cb6f02c70bec3af40cf96b6033e5b480cf96de033e00a80cf96ba033e0b180cf8306033e03a80cf819e0ac617c82b18fae0ac63ee82b190d20ac601f82b1846e0ac615882d78f420b5e3e581ae85630be4158c4f7056319e4158c81705631ba42564237848e08de12183f082c72da40b1c23702c7091c0b1c2d702c71f2c0b1c17502c714240b1c12702c72dbc0b1c2f902c708dc0b1c7a102c7091c0b1c00302c72da40b1c2d702c71f2c0b1c17502c7163c0b1c34f02c72d9c0b1c0ed02c72d6c0b1cb5d02c721a40b1c0bd02c701240b1c32902c72d5c0b1cb6702c72d6c0b1c01502c72d740b1c7d702c70ac40b1c70102c7111c0b1c25702c717cc0b1c22f02c709a40b1c78d02c701ec0b1c28102c7058c1acc57d06b32d941acc8a906b315dc1acc51306b31afc1acc66d06b31a0c1c442d796de0b5e17c87dc846f2dbc11bc2f9046f1f7411bcb5b046f2da411bcb5d046f21a411bc2d1046f08dc16bca0305af14545b2423796d208de1a7823796ce08de076823796b608de5ae823790d208de168823780921812076c93301db0fbc3c440bd96b602f600a80bd96ba02f63eb80bd952602f611b80bd81da02f640b80bd882a02f637480bc846f2dbc11bcb5f046f0bcc3ee40ed96de03b617d80ed952603b65ad80ed96d203b600a80ed96ba03b63eb80ed90d203b640b80ed817a03b637480ed8cf603b629780ed914603b65ab80ed848e216a05eca93017b2d6c05ec015017b2d7405ec845017b0ea405ecb69017b27e405ecb6f017b09dc05ecb67017b081405eca31017b2d5c05ec0bd01db0b5c076c07501db2d94076c35901db01341de403390ca205200ac01500671cec1c54015824e00565b7801585e600562ae801596d200565ad801596ba00563eb801586a60056019801581da0056123801588f6005629a801590b6005600a823796ae08de30d823784ae1782076cb6901db03b411bc243046f14d411bc85b046f156c11bcb57046f095c30d40ed96d203b639a80ed86de03b61db80ed84ae156a019cb5b00672d74019cb6f00670bcc019c35300671f5c019c0ed00670e4c019c033046f08dc222c7a5088b17d437a42378aba08de5b4823796ba08de00a8237865208de4f782378a8e0dfa019c0ed00670e4c019cb5b00672d74019cb6f00670bcc019cb69006711ec019c49d00671ca401940ed96de03b617980ed8aba03b65b480ed96ba03b611b80ed848e03b623d80ed868e03b600a80ed93de03b2216cec707410e2e5ad838b96ba0e2e5b7838b85f60e2e093838b86a60e2e00a838b871610b61b3842d8e7a10b65ab842d817e10b603a842d96d210b6504842d8e7e10b62ae842d8fae10b60bd842d8c0610b621f842d8a5a10b6028842d8e0a10b61c9842d8a9e10b61aa842d8fde1b4a1c5c73d07172d6c1c5cb57071702fc1c5c07507172dbc1c5c2fb07172d741c5c7d70717180c1c5c40906a721a4392434184860e3a19fc42d067f0bec19fc075067f010419fc0bf067f045419fc153067f0d4c3ab401596ca00560268014866f090c24b42b196d20ac64f680ed8a8e1c0200acb65002b049c00acb6f002b2d7400ac0ed002b0054158cb6f05631574158c73f05631cc4158cb6905632814158c2fb05630ac419bc605066f0efc19bc393066f0ff457242b196de0ac617d82b196d20ac63e582b1848e0cea00ac73d002b2d5c00ac075002b2da400ac2fb002b2d6c00ac7d7002b05ec00ac42b002b0ac400ac337002b089c00ac015067f2dc419fc2ff067f2a9c19fcaf908a10ac617d82b196b60ac643482b185820d0200acb57002b17c400ac445002b0e2c00a40ed824e03b65b780ed85f603b65ae80ed96b603b612180ed867e03b609380ed81da0ac65b782b185f60ac624e82b182f60ac65b282b184860ac631882b196ce0ac65ad82b196ba0ac63eb82b196d20ac627082b185621bc2270cb6f09c32d94270c24309c30bec270c63109c32d9c270cb6909c32d74270cac909c310ac270cb5b09c31f5c270c2b109c31bcc270c69b09c31aac273449d848612765ff849d90b62d5a158c2430563216c158c2b109c103b65ad80ed96d203b609380ed96ca03b624e80ed96de03b617d80ed848603b60bd80ed955a03b629a80ed81da165e2cb85b5870e2b6a076cb5b01db2ab4076c55d01db2d74076c7d701db2a4c076c33f01db1d54076453582f614d61c985358e46089224ec17b093b090c24ec597093b2dbc24ec2fb093b2d7424ecadf093b2a4c24ecb5b093b138424ec535093b12741a1455d824e15762ae8b6e85df0bbc3c5455d8ece15762ae85b5885611722d9c2430c6115765b4855d8f1215762ae85b396ce16ce49985b3884a2d922aec2f30abb15742d9c5b30b6b090c2dac17b0b6b18c42dac21f058516ce56d85b3952e1dba2d3c25f0cfd0ca617783288b3b13cc200440f881e2d7a271cb6909c72dc4271ca5f09c501960328b5a863b0f7418e459193f6203206bca9701ad162e50287148af3)) (q (ReplayFast.packedGroup 6 0x72602d81c98fbe034a05fc015017f090c0fb40b389a602ce5b380b381da02ce1c980b385e602ce2ba80b3940a181203ac07d00eb0bcc03ac0bf00eb01d40a940a789a6029e5b380a781da029e26780a78992029e1c980a780fa029e00a80a786b2029e08d80a796e2029e17980a7829a029e5ab80a7817e029e03a815280fb005403ec09d00fb0d6403ec11b00fb2dc403ec2f300fb01f4053c0a701670e4c059c4d301671324059c4cf01672d9c059c0ed01670534059cb5701670294059c57501670bfc059c429016505360bd814d8e7a053639c814d8e960536121814d88ce053a053c07d014f05ec053c015014f2d74053c09d014f0d64053c11b014f2dc4053c2c1014f0bcc053c0a7029b0e640a6c0e7029b090c0a6c623029b02940a6c49d029b2d5c0a6c3fb029b14b40a6c739029b1d2c0a6c4e9029b132c0a6c729029b0d9c0a6c3c1029b12540a6c297029b16240a6407d885201f20ddc243037501f6179807d813a01f603e81c996ae072605281c98392088e1c9822389a6088e111822f81362d9a111c2f3044715d4111ca050c09072604e81c980fa07265ab81c980ea072617984c080fb005403ec2f300fb01f40e4c1c904470e9c111c70f03e1072605381c987f6072654b81c989d6072642285d6821f0314087c3a7021d01f6269807d96ce01f6076807d899201f61c9807d802a01f65ae807d86b201f608d807d96e201f6179807d825201f6121807d839201f60fb807d8e0201f6526807d80fa088e10282238f46088e14082238fbe088e31082238996150a03ec35900fb046c03ecb7100fb027403ec4d300fb2d9c03ec0ed00fb0e4c03ec70100fb293403eca5500fb0bcc03ec24300fb216c03ecb5d00fb0cdc03ec4cf00fb132403ec01500fb0b0403ec07d04471444111c4a904471884111c2fd0447014c111cb6504470a04111c04f044722a4111c637044718e4111c39704470704111caa1044704dc111c3f9044701ec111c22f04470784111c6fb04471c14111cafb075907de26481f7899e07de2998528839313240e4c4cf039314cc0e4c393039314a43024129872604a62ba8129940a1812092c845024b12e436a41158c2604562b4811582520642059c3930167134c059cb670167177c059c46301670cfc5b240a58486216a04ec1c9013b0bcc04ec47b013b0d6404ec11b013b2dc404ec2c1013b10a404ec463013b117404ec767013b181404ec613013b029404ec45b013b0f8c04ec543013b27e404ec487013b280c04ec09d01671434059c75b01672d94059c4ab01671764059c28b01672ec409240a58852029623180a581660296052811585e604560fc81158392045623d811588ba04563b381158c0a045656a81158446045618b815281670054059c4ed016713ac059c42901670724059c2f3016711ec059c45d01671d9c059c60501672b54059c0e7016702cc08ac1f7022b0c5c08a41f7866a1892059c4290167121c05941c985de072617981c9872607263ac81c9952e07261ac81c98582072621381c9862e07260e481f783ee130e21484c38daa130e26184e78c4e124a118cb670463134c11844e18ac62d5a0a7c14f16d10bbe1778b5e8997169424bcbff05ad11461b884518a1e2b72222c59d16bd0fde1c38b6485db0bb41e143bd96b60ef65578554877317b41dcc2e3077336f41dcc77d1b5908267d8820996d2082610483b98f020ee61c683f683cb1b0c0f2c6cb03cb0794186438b8a6211620f5c1eb0f750e260628389818e1a6a1bdc52116b90d2e5b3834b89960d2e1a5850681df071c077c0ef03a10d66179830a855710e4155cf7105550d4e0458353811a0d4e05c85d6868f05ec1a3c177068f05d41a3c4f916ad0c9e12183868617090c1a342fb8fa22b6a17cc395096503ce079854285af2a5c33340af96ba02be05782d78d2a0b5e2298b5a815f2d74057c62f015f071c057c4a7015f02bc16bc4e505af2d6c16bc86905af1a6c16bca950fe10ac61218346826b2a5c09a41b18362073214bc7e316b908de277845c83eb10943fa41b18ece11720c1c393036104d621583b882672da4099c0ed0cd5046e185801481a709a4069c61b0ff9033e0868856817b2a5c27d405b818a016e0608814802b2dbc00ac01500b72d6c02dcb5d00b71f5c02dc0cf00b7034c02dc0bd00b72d6c02dcb5d00b71f5c02dc01500b72dbc02dc0cf00b7016c069c2f91025016e5ad805b819e016e02d80d3802a034e5ae80d38fae034e37a80d396de034e5ae80d38fae034e1b380d39026034e00183e2819f016c067cb5b019f2dbc067ca97019f0bec067c0cf01a70b3c1f140cf80b6033e5ad80cf96de033e5af80cf85f6033e5ae80cf8fae033e3aa80cf86a61bd202dc0cf00b72d6c02dc01500b72d7402dc3a900b72d6c02dcb5d00b72dbc02dc2fb00b7016c05ec869017b0d4c5af405b96ba016e5ad805b8fae016e00a805b819e016e54a805b846e016e5b7805b85f6016e02d80bd955e02f640a80bd96ba02f606280bd867602f605e80d3826a034e37180d384ca034e36b86d4817b2dbc05ecb5b017b1d542db405b96ba016e5ad805b8fae016e00a805b96d2016e05e805b819e016e54a805b81a6016e54b805b82c6016e5b3805b846e016e5b7805b85f6016e1bd805b8de2016e2f9805b81da016e20c805b8676) (ReplayFast.packedGroup 6 0x3b4047cb6f011f00b4047cb5d011f0dec047c161011f0fe428c407196de01c60168071803601c61238071809201c601d807190b601c65ab8071874e01c6093807180ca01c60b1807187f601c65b4807196ce01c626480718236075200dc01b00e32dbc038c02d00e301c4047c03b011f14b4047c43f011f1324047cb69011f0c4c047c501053901c6121812680372dbc00dc02d0037006c038cb5f00e3090c19d406596de019629f806583da1c3a00dc03b00372dbc00dc01b00cb1324032cb6900cb0c4c032cb6500cb0134032c0bf00cb090c093401b96de006e016801b87fa006e1fd801b8076006e1b3801b8092006e093801b815a006e121801b814a006e5ae801b8582006e33c801b96ae006e00d806580420196374806588f2019636f80658e1e01961168065844a019637d80658e9601960a3806586aa019622380658cfa02f2010c12700432dbc010c0ad00430c1c010c2c100430124010c243004300b4010c3fd00430fec010c0ed00432dc4010c03b00430d9c010c06500431524010c02100e308b4038c22500e30f04038c07d00e3008c038c071011f2d94047c71b011f2a8c047c08f016b184c05ac135016b166c0b2408f824e023e5b7808f815a023e183808f8582023e016808f96ba023e121808f8076023e1e8808f838e023e0e7808f82ca023e0cb808f8202023e04780b5882202d60f080b5823e1bea010cb6f004300b4010cb5d004300ec010c0490043049c010c0a500432d5c010c09d00431f5c010c297004302b4010c3070043090c010c003004305ec010c3b300430dd4010c139004319d4010c84f004312b4010c021016b001405acb65016b01c405ac5c5016b1c6c05ac165016b069c05ac1b9016b0dc405ac40d05350196093806596de01960328b688093049c024cb6900930494024cb65009304cc024c11700932dbc024c065009303b4024cb7100931c7c024c243009300b4024c14d00930e9c024c0b500930de4024c73b00931cd4024c74500930c9c024414d822e05365b7814d80ca0536121814d805a053618b814d8fda0536215814d95b605362c5830a822f03b408bcb71022f2dbc08bc065022f2d6c08bc5cd022f182408bc42b022f145408bc117029b01340a6c317021104ce099814d96de0536121814d805a0cea024c04d00932da4024c049029b03b40a6cb71029b12540a6c269029b16040a6c009029b122c05f413396de04ce5b48133824a04ce5b28133805a04ce099814d940a0536193814d843a0ff2099c049026713cc099c12502672d94099c60502671d9c3ca412596d204965b78125940604960928133952e04ce099814d89e605362e981f082672dbc099c243026700b419d412596d204965b7812580ca0496501812580920496016812589de049623d87988237090c08dc0ed02372dc408dcb6f0237114c03a4049824e01261c9804996de0126016804987fa012608d804981da01265b8804996d201265ae80499466012651380498e3e01260248772817b03b405ecb71017b137405ecaa3017b10ac05ec6b7017b1c6c05e411b96de046e0328b6881db2dbc076c12701db046c1ac40c1809a02fe229807c817b1fb45b240b390521c02031c0ef00c70744031c0630b5902c65af80b189e60b4204ecb6f013b000c04eca97013b125c409403b96de00ee01d802d85e600b60168b5e80772dbc01dc03b013b2da404ec4d3013b2d9c04ec393013b03b404ecb69013b281404ec5750c0901a61c98069857a183201dcb690077281401dc3fd00772dbc01dc5750077049c01dc06500770c2c01dc2c10077046c01dcb7100771c7c01dcadb00772b8401dc03b00d302f404e403b885600ee032803b85e600ee2ba803b861600ee00a803b816600ee1fe803b88ba00ee231803b810600ee296803b860e00ee058803b8eb600ee01d80698a0601a62a080698b9e01a603481ba817b10ac05ec76708b902ce373812881632814058c42b01630bcc058c3a701630e7c058c6b901632d9c058c45d016304cc058c27d016309ac058c2ff01631254058c3fb01631dfc058c15b017902b6179830a80eb01d4056c2f3015b090c056cb5d015b14dc056c33b015b15d44514075848601d2053c203014f0804053ca9307d502765ae809d8c0a0276192809d8fbe0eda03ec57d00fb02b4283407580ca01d6179807590a201d61ac8075858201d6213807580ea01f65b3807d81da01f61e3807d838e01f60e8807d8c2601f6130807d95ba01f61fd807d954e01f6058833c80eb0bcc2d94065885201965ae8065813a019619b806586b2019608d806596e20196121806585e6019603a80658a5a01961b3806587f601962748065952e0196330806580fa019600a8065858201962d38065824a01960bd80658c46019620e8065868201963208065878201963188065814a01963098065843e019603280a796ca029e5b380a796ae029e0a680a780a6029e45480a78a6a029e02780a78afe1b2203ac4c900eb005403ac4cf00eb02cc03ac53300eb01d4053cb57014f029c05fc4d3017f2d9c05fc07d017f0bcc05fc0bf01831b54060c153018319ec060c4890183086420f40bf86b202fe08d80bf96e202fe5ae80bf872602fe26980bf96ce02fe07680bf814e02fe03a80bf96ae02fe05f80c18e02030652680c194aa030606280c18182))) (q (q (ReplayFast.packedGroup 6 0xc2c036c42900db0b04036c10b00db12f4036c28700db06bc036cb5b00db01ec036c6e100db01b405ac4d3016b02d4064cb6701931a5c064c69d076102f600d80bd848602f601180bd88f202f60e380bd8c2602f656d80bd81de02f620f80bd96d202f617880bd817a032635d80c9819203b65ad80ed8d1e03b600a80ed848603b61c780ed838e03b630980ed861603b610f80ed858203b636280ed897a03b60d780ed80f603b637080ed834a04ea064c4a501930624064c5ad019102f600d80bd848602f601180bd88f202f60e380bd8c2602f656d80bd894a02f607780bd883e02f605e80ed831203b62d680c98a6603265b480c985e2032612180c98616032616080c9897a03261e0852c817b006c05ecb5b017b008c05ec479017b090c05ec1c7017b184c05ecadb017b1aa405ec2f1017b01b405ac01b016b090c05ac023016b11e405ac1c7016b184c05acadb016b0e3c05acb65016b129405ac41f016b132405ac5d3016b067c05ac891016b1dac5ae406d8cc201b634d8b5c8047008c036c7cb16d100ee1b384da80630fd45b3402385e2008e011803180761542011c01b00472a5c011c003004711dc011cb57004702d4011c7110047015c011c02300631cec05e402385e2008e18580238036008e01d8023952e008e001802388ee008e5ab802385e2008e05a802380ae008e388802389b2008e0118031806201b6071806d819207e2011c01b00472a5c011c003004711dc011cb570047090c011c03b00470bc4011c0b500471c44011c057004702f4011c185004701bc011c2290047008c036c06d02c902f638780bd807e1c2205ac8a3016b0b0405ac2f1061500ee5b4803b8f9600ee431803b96ca00ee1c9803b807602d62e880b5884a117201dc03b016b2da405ac2f1016b1cbc05ac2c1061502b64b7879a80770bc401dc03b015b015c056c425015b2d94056c06907f900ee178803b807602b654b80ad815a0fea01dc03b016b02f405ac01b016b03b405ac477016b2d5c05ac2f1016b02d408bc711022f045c08dcb5b023700fc05b41178036045e5ae8117955a12c2076c1a915c102d60fc80b5816a117205ec003017b02f4076c10d00ad02f617880bd87f602f60e680bd8ece117205ac767039902b63c481cc807700ec056c2f1015b149c056c429015b06c41fd403b803600ee214803b8c4e00ee00d803b85e200ee214803b807602b62a180ad952e02b615880ad88ee02b65ab80ad848602b616580ad8e1e02b61eb80ad859202b65b880ad815a02d65b480b5940a02d617f80b589ae02d611280b580f202d613e8b66815b1f2c5b440a5803602962148626811f0bdc047409d8e562da204cc25f04fd023e34d8b5c80eb10a427a4071803601c633d8071840201c60fe80d280cb0744032c1cb00cb127c17e405b866e2d7a024c01b00931f94405403b84be150a016c4890035008600a8d1680372d6400ac015003703b400dcb710037006c010c24700430124010cb6f004300b4010c03b0043216c010cb5700430194010c04d0043013c010cb650043023c010cb67004322a4010c02100b70e4c02dc2bd00b715b402dcb6900b7295402dca4d00b729cc02dc20500b7125402dc3c700b7186c02dc1c100b704dc02dcb5d00b701ec02dc63f00b71f7c02dc05b0959008600d8021848e00860388021804201d644a812680432dbc010c02d004314b4010c0650043011c010c035004303b4010cb710043006c010c24700430124010cb5d0043146c010c32900430c1c010c02100eb08b403ac22500eb0f0403ac02300eb01d404cc42b02c901d6076807596e201d65b7807580ea2da2010cb6f004300b4010c52d00430ff4010c379004311e4010408f8036023e123808f96de023e016808f89a6023e1fe808f8092023e5b7808f805a023e318808f86ea023e23c827680cb006c032c24700cb0124032cb6f00cb00b4032c065011f2d9c047c4d3011f18c4047c3fd011f0dd4047c47904ed0196093806580360196123806580e201965b78065805a019601d806580ca023e047809987f60266024809990b602665ab8099813a0266001809987fa0266448809996ba02661d180998fbe02665b4809996de02660168099807602660328099811e0266296809986ce026621580998036026612380998092026642d809996ae0266076809996e202661028099892a02660ae80998aae026600480998132029605f8320811f10ac047cb6f011f00b4047c01b011f091c047c049011f216c047cb57011f03b4047cb71011f0e4c047c4cf011f1324047cb69011f14cc047c0bf011f0814047c529011f0744047cb65011f0754047c17b011f0af4047c14f011f2d74047c7df011f016c084406580360196123806580e20196032808f912a049a038cb6f00e300b419d406580e201965b78065805a019600d8065848e019601d8065811e019629f806590b2019626480658a5a01962a6806580ca029606285c4811f2dbc047c02d011f006c047c247011f0124047c03b011f216c047cb57011f03b4047cb71011f1204047c163011f0fec047cb69011f0d9c047cb67011f0e4c047c4cf011f1324047c0e5011f0814047c533011f02fc047c613011f0744047cb65011f05bc047c219011f15b4047c621011f2934047cadb011f2b74047c4bb011f2a54047cb3d011f) (ReplayFast.packedGroup 6 0x1224064c8a90193005c064c5910193186c064c6c9019309040c840b596ca02d601680b5885602d605e80b5813a02d644a80b595ae02d65b480b585e202d618580b58c0a02d605a80c993f60322022c0bd008b2d94022c2f1008b0e4c022c2bd008b2da4022c04501bb225406ec0a501bb0c2c06ec5d301bb02d406ec9fb01bb2b54064c15501930b240a5404580360116016804588560116313804596ba011600a80458036011601180458192011623c804589a601165b38045893201165b28045857a01162648045899e01161c98045805a011617880458486011636180458616011606e8045808a039625f80e580f6039622184e081bb006c06ec24301bb075c06ec1d901bb139406ec45701bb107c06ec1cf01bb2dc406ec04f01bb00fc06ec48901bb184c06ecb5701bb1ce406ec20b029d032605e80c995ae00b205ec01b017b005405ecb65017b00b405ec42b017b303405ec96f017b25dc05ec627017b02f4064c4d30193174c064cb6701932254064c3f516b902f600d80bd802a02f601680bd92fa02f621580bd8c4e02f617880bd861602f64bb80bd92de02f660680bd817602f612180bd817a032623c80c995c203265ae80c9861a032606480dd9146037620b80dd89e615c2064c1f901932d74064c46301930fec064c45d019314b4064c5a101931c3c064c72901930d9c064cb7101932d6c064c6fb01932a8c064c5cb019303dc0c640bd85e20ff205dc2c101770bc418540b58c2602d601680b5804602d622480b5981a2d92036c01500db105c5ae402d803600b6011802d816a00b6036802d952e00b65b4802d85e200b6121802d817600b60bd802d82ee00b65ab802d8cf600b6419802d8e8200b65b3802d805a02f61fe80bd85e202f654b80bd8e8202f654a80bd814e02f60bc80bd82de02f618580bd858202f626480bd8b5a02f614680bd817a032630980c988fe032656380c981ca03260cf80c986ee032637b80c9885e03265ad80c984d2032628580c983c619ba05ec01b017b132405ecb67017b0d8405ec177017b2d5c05ec67b017b05ec05ecadd017b02f4064c0bf01932d6c064c34716b902f600d80bd872602f65b380bd96ae02f65b280bd857a02f60ac80bd8a2602f636780bd9342050a05dc01b01770bc405dc02301770c2c05dc2c1017702d405dc06d01772da405dc243017702ec05ec4cf017b132405ec0bd0193107c064c0ef0193071c064c533019316b4064c6130193029c064ca9501932d6c064c28101932b74064c79b01932ab4064c26901930eac064cb5d01930c3402840bd89a602f65b380bd96d202f602680bd8c160f1a05dc06d01770bc405dca970aa102d600d80b5804602d605d80b5816a02f60b780bd82f602f603680bd952e02f617880bd848602f621480bd817a03265b380c986c203262b980c98336032626480c98b5a032631080c981e6019205dc01b0177090c05dc02301770e3c05dcb65017701b405dca9701772da405dc2f101770c2c05dc429017702f405dc2c101772b5405dc72b01772d9c05dc6390177107c05dc0ef0177071c05dc4a50177032405dc10b01771c4405dc0bb01bb2d5c06ec4bd01bb06bc06ec58f01bb019c06ec06f01bb099c06ec18b00ed032601180c98486032603680c98852032656a80c996d203261c780c996ca032639580c9817a03265b380c98c7203260e380c9894a032620f80c985e2032618580c98582032614380c996b6032607680c98192037625e81ae81930054064c01b01932d6c064c0b5019301b4064ca9701930bc4064c07b01931b84064c0c901bb268406ec45b01b903b601180ed848603b603680ed885203b656a80ed96d203b61c780ed96ca03b639580ed817a03b65b380ed8c7203b60e380ed894a03b617880ed912a03b610880ed8ba603b630280ed845a03b629d80ed841e0ffa064c06d01932a5c064c2f101930fec064c4c90193067c2fb40bd80da02f617880bd89a60ff2036c01b00db008c036cb6900db11e4036c0bd00db029403640bd848602f656d80bd89660fda036c01b00db01b405ecb69017b01d405ec243017b008c05ec479017b0e3c05ecb65017b1cac05ec711017b166c05ec2f1017b0c2c05ec895017b02f4064c80b01930554064c81101930b24064c30901932dc4064c46301931174064c08301930324076cb6701db134c076c0a101db1d44076c2c301db1ec42b440c98036032612180c988f203261c780c996ca03265b480c9822a03260e380c98586032602380c98c72032608280c993f6060a05ec01b017b090c05ec023017b11e405ec38f017b2d9405ecb69017b01b405ec895017b0bc405ec3130cc101b600a806d803601b6178806d861601b6160806d96d201b603680bd809a02f65b280bd896602f621480bd848602f604e80bd88f202f601f80bd96ae02f624280bd817a032637080c9808e032601a80c9809e032645180c9897a032622e80c988c6032602f80c9810603263a880c98726032626980c98b1a03265b380c9921e032600b80c98c72032616980c98da2032616481dc817b1f9400d406d803601b6011806d88f201b6121806d838e01b6309806d95b601b603680b5803602d6214862680db0054036c01b00db02f4036c02300db11e4036c24300db071c036c61300db2b6c036c41f00db2da4036c2f100db)) (q (ReplayFast.packedGroup 6 0xfec068cb5b01a3133c37640cf802a033e00d80cf874e033e38880cf8192033e5b380cf8932033e01680cf8e06033e4218b5c81930e9c064c70f01931dbc064c01b01930324067c0bd019f134c067cb69019f1c44067c02d019f1c0c067c7cb019f0e9c067c70f019f01b4067c2f7019f2d74067c815019f21bc067cb71019f0d5c067c68b019f11bc067c0cf01a301745b240cf90d2033e5ad80cf852e033e29580cf92fa033e19780cf8922033e27880cf8fd6033e29980cf81f2033e07f835a8193006c064c0bd01932a4c064cb6901931c44064c02d01931c0c064c7cb01930e9c064c70f019301b4064c6130193280c064c9ed01932d94064c04d01931d04064c2f701932d74064c86901930d8c064cb5b019309a4064c00910b102f600d80bd805a100205ac01b016b01b405ac3a7016b1c4405ac02d016b111405ac703016b02d405ec2d7017b13a405ec3b3017b2d7405dc015017714ac05dc869017721bc05dc76501770b3405dc84301772d6c05dc533017709bc05dc5050177132410640b5803602d601680b58e2202d638180b5880202d65b480b596ba02d643480b590de02d65ad80b596e202d626a80b590de02d65b880b58eca02d643480b58a5602d625280b5893e02d634580b596b602d602980b581fa04c2057c01b015f0054057cb57015f2d94057c63f015f0d14057c8a9015f24cc057c1c105a501b600d806d848e01b612184008093006c024c06d009300b4024c0af0093012405ac711016b02d405dcb5b01772a9c05dc3e70177091c05dc3fd017717e456f40b5803602d621280b5815e02d602480b58e2202d602680b5821602d608480b596d202d603680b5805a02d605a80bb817602f629980bd839602f637283fc8177006c05dc62701771c4405dc3670177002405dc7190177153405dc54501770b4405dc0b101772d7405dc53d0177091c05dc3c101772d5c05dc3750177030c05dca9302b902d602680b5805a02d605580b582f202d625380b5817e02d61a880b5848e02d607380b584f20b42057c01b015f2da4057c425015f00b4057c7c5015f1bac057c711015f040c057c279015f0134057cb5b015f14f4057c3ed015f2d5c057c47707f901b65b4806d80da02be01680af8dd602be4378b5c80db00b4036c06d015f091c057c2d1015f21bc5ae406d803601b6215806d809201b6313806d8e2201b65b4806d809a01b6016806d80ba01b6058806d80da02be05f80af96b602be55380af815e02d623c80b58bf202d62d78ae0815f006c057c367015f00b4057c0cf015d01b600d806d86ce01b6004806d878201b62a2806d88f201b630e806d834201b6549837a80bb013402e4049809a012601680498e06012642b80498f52012202ec10300931c64022c0bf16b500b605a802d85e200b60168045809201161218045808a0176068805d8e1e0fea022c01b008b008c022c04500bb02d402ec2f100bb00b402ec04900bb10ac02ec24300bb2da402ec30b00bb01b402ec0bb00bb225402ec45d00bb0e0c02ec76700bb0f2c02ec3d300bb2d9c02ec05d017b0ff423c405d809a0176085805d80ba02f61c380bd8b3602f616287508177006c05dc2f10177008c05dc30b017700b405dc42b0177011405dc04d0177012405dc0b5017701b405dc10b0177017405dc2c101772da405dc2430177109c05dc19b01771e5405dc47901770f2c05dc3d3056501b600d806d8e2201b64bd806d92e601b205ac01b016b2da405ac045016b00b405ac42b016b008c05ac0b50177225405dc45d017709ac05dcad3017711e419340b5802a02d626980b596ce02d626480b5899e02d601180b5805a02d602280b5809202d612180b5816a02ee03d80bb843202ee37080bb8c5e02ee28380bb833a02ee0cf80bb84f62d7205ac01b016b090c05ac2f1016b008c05ac02d016b011405ac049016b02d405dc4c90177013405dc1af017711e405dc17501771d5405740b596d202d626480b5899e02d602280b5804602d612180b5843a02d621380b58a0e02d63d58b5c8093006c024c42b0c4d011600d8045805a011621580458c4e0116022804985e201261fd8049802a012602480b5808a02d65b280b5805a02d617880b5848602d616b80b58e1e02d606880b592de04fa024c0bd009300b4024cad70093006c024cb69009302d4024cb65009300b4024c42b00930274024c2f100930c2c024c89500931c44024c0490177184c05dc37f017702ec064cb5701930db4064c4b901930554064c2c90193086c24d40bb816a02ee02480bb96ca02ee01680bb885602ee04e80bb912a02ee30980bb86fe02ee12780bb96d202ee17880bb861602ee5ae80bb894602ee05d80c98e96032630d80c9877e032624a80c9849203262178b708177006c05dc0bd0177090c05dc2f1017700b405dc0b501772d7405dc4a3017710ac05dc895017702ec064c4b90193124c064c867019317ec064cb5b01930f14064c23901932d9c3b44049803601260118049805a01262158049848601265b280498e22012623c80498b3601265b48049816a012604e804985e201261858049912a0126022804989a201260e3804996ae01260238049819201265b3804988c6012622e804980be012604180498ea201263a18049869e0122064c01b0193013c064cb5701932d94064ca250193) (q (ReplayFast.packedGroup 6 0x8362ab820d84a60836551826881170264045c02d01170b44045c765011714ac045c86f01170aec045c031011710a4045c08b041b0294106c5cb041b2044106c2d7041b2d5c106cad5041b150c106c0c3041b12a4106c21f041b2b5c106c6cf041b0dfc106c241041b093c069408b8062022e016808b85a2022e3b2808b8a56022e214808b90de022e15d808b811608365b8820d852e0836166820d8a2e0836275820d8d1608363e0854282d70e4c0b5cb5d02d700c40b5c02d02d702c40b5c52b02d713cc0b5c42902d7103c0b5c3f102d71d940b5cb7102d70aec0b5cb5b02d7022c0b5c16b041b13ac048420396ba080e10187b884171c0c105c843019d08163da820590822d72045cb5b0117022c1d7420396ba080e2db820381ae1a6a099c07b0267075c270409f9186027e46681328133026404fc2f716dd02660188099813e026604c82038852080e1388108813f1da404fcb67002d02660ba80998132027e12f809f8ed2027e5b3809f802e027e240809f8852027e018809f8216027e051809f8876027e04f846283e3091c0f8c243066107b61b38b6e821b2d74086c0d506d1032608680c9819207b602d81e596be0796279833081932dbc064c0c903cb00b40f2c2ed03cb090c064c80901930434064c1e501932d9c064cb6901932004064c80701932d7c064c70301930cc4064c7c50193091c064cb6f019320cc064c19101930bdc064c0ef019107965b781e5952e079617b81e589a60fea0b6c16d0b8d006e0f2801a83cf0d1c00d41e388ee006a0f0c4b900350776222801a83af121400d41d58886006a00ac01503ab0b4c00d4021804210f20e6c4cd003503d601080f4802f005c00d415982b2006a0e4c01b0393008418e41bb80420ae20dcc01b037300841ee41b1803606c601083148123024400d41af8042212a0d4c0210545069e0108468834b0084157419f8b72006a0cec7f10035065e3f2801a8323122400d400f801e006a0c6c0210c1d062e201801a831319ec00d41858b06006a0c1c6a5003505ce33b801a82cb005420b415782ae006a0b1c01507e90506010814082b7008416f415388f2006a0a6c4770035052e313801a828f163400d41438ab2006a09fc30d003504ee23b801a827311cc00d4137802a1262099c48f003504be22a801a824f00542104125880e006a090c6350035047e4d3801a82370ec400d4117802a1bba08ac9a100350416322801a81ff18fc00d40fd8e26006a07cc70d003503ce388801a81e319ec00d40ed8d8e006a072c6db0035037636e801a81af1b6400d40d58d96006a068c6c30035033e00a8504817b005437040b5803602d60bb80b58cf62d5a02dc05b16dd004e01a80138026042a02dc02d00b501b600a86e080b320dc02cc2e100b336f402cc77d08d9010e11580438242010e0788043838a2d72018cb6f0063006c018cb6900631c44018c043006300c45ae404380461f12018c01b0063010c018c0cf006302f4018c17b006302d4018c06d00630e9c018c711006300c402cc02d00b32f1c02cc70300b31ee402cc05d00b32d6c02cc05901a30134068c0d70901016600d8059802a016631780598e2201664bd805992e6016620b805987ea016603d805996ce01661158059879a016608c834a8063006c018c0150063010c018c0bd006305ec018c0b5006301b4018c3a700631c44018c74300631054018cb5700632d6c018c03f006305cc018c1c70063184c018c38100630024018c36f00630164018c39f006325ec018c9730061016600d8059802a01662798059874e0166388805995b6016656e80598e3a016654a8059955601663d684168087006c021c711008700b4021c7030087033c021cb5d008721bc021cb71008721a4021cb5b00872da4021c7c5008714ac021c40100871f3c021c44500872f1c021c0b500872d94021c97d0087280c021cadd00870dc4021c44d00872a54021ca93008702f4021c7fb00872a5c021c17b008701b4021c3a7008711bc021c68b00870d9c021c27900870344021c30d00870a24021c1e700871aec021c04f0087010c02cc61500b3074402ccb5700b314cc02cc4ff00b3035402cc01900b30d7c02cc0590fd5034600a80d196ba03460bd80d18932034628280d18dfa034603d80d18456034622380d18496034606880dd8bd203762f5827481a304bc068c47501a3191c068c5610ea5033e00d80cf816a033e5b480cf80da033e38880cf805a033e38180cf8f8a033e06780d196ce034626980d187fa034629680d1889a034602e8b64819f2da4067c0cf01a300fc068cb5701a301340ea40cf8036033e00a80cf8e22033e5b480cf805a033e3e280cf8e06033e20080cf888a033e05a80cf817a033e0bd80cf80da033e1d380cf835e033e0e380cf81de033e03d80cf8c26033e06480cf889a033e56d80cf85f6033e5b280cf827e033e02e80cf85ae1202064ca9701930ff4064c58f019318ec064c4cf0193014c5ad40bd803602f605a80bd96d202f603680bd874e02f638880bd8e1e02f605e80c98f96032601680c98e06032606480cf889a033e5b280cf80ba1202064c01b01932da4064c0bd019313cc064c711019300b4064c70301931f2c064c3a701931c3c064c06d01930324067cb67019f033c068c83301a32054068c2f701a3163c068c63b01a3) (ReplayFast.packedGroup 6 0x1de0418077813601de06d807788c601de27580778a9601de5b88077825201de0528077952e01de0aa8077876601de22e8077899e01de02f8077805a01de03b8b5c808f0094023cb69008f134c023cb67008f2d6c023c031008f026c023c429008f1174023c4cf008f1324023c05f008f1204023c0a3008f022c023c0a5008f14cc023c5cb008f2d5c023c047021f0194059c1cb0167184c40d4047809e011a045c7cb011728141354083804a020e018808396b6020e02f80838852020e26c80838f0e020e0858083821e020e5ab804789a6011e5b3804796d2011e02680478322011e5b28047857a011e4548047828e011e18980478166011e12381f6804b2d6c012c083004b00c4012c05f004b10a4012c0fd004b00b4012c025008f036c023c463008f1174023c767008f2d74023c04701172dc4045c4590117143c045c54b0117172c045c285011713ac045cb5701171204045c68b0117150c045c1ed01171684045c53301172da4045c61301171744045c4a901170b34045c55f0117223c045cb650117006c2044047805a011e018804796b6011e5ae80478852011e2318047814a011e437804788e2011e1238047808e022e2e5808b807e022e0bb808b85aa022e387808b8eee022e29c81c6808f0294023cb5d008f2d5c023c033008f21bc023c429008f1174023c083008f017c023c02d008f2da4023c04701171bac03b40338fbe00ce39c803280ef026403bc86f00ef11c403bc24700ef0e3c03bcb6500ef2d5c03bc76700ef01c4098404796d2011e5ab80478852011e22e80478ece011e04c8047814a011e02f804782a6011e419804795aa011e380804796ba011e52a8047949a011e3ef80d2804b0264012c0a5004b2d6c012c083004b00c4012c05f004b10a4012c0fd004b03e4012c02d004b1364012c787004b042c012cb57004b0134012c45d004b1d9c012cb69004b0094023cb71008f011c03bc48100ef07b403bcb5d00ef21bc03bc47100ef1bac03bc24700ef022c03bc0770257054c095cad5025701c40a7408b96ba022e0ef858680ef2d9403bcb5700ef04c403bc20100ef27ec03bc74b00ef22bc03bc08b00ef096403bc6c900ef0b6c03bc1210255011e026804796ca011e5ad80478132011e54b804785ae011e38780479042011e1d9804782aa011e14b80478e96011e03b8130804b00c4012c429004b2d6c012c4d9004b2d5c012c10b004b0134012c463004b00d4012c047004b0294012c083004b143c012c09f004b0b5c012c70f004b2084012c3b3004b0a5c012c4f1004b1d0c012c077004b1684012cb5d004b190401241318c6e04c60a781318012119a04fc481013f166404fc68b013f1684098408b96ae022e3a5877a810700c4041c4290107001c041c4e901071294041c54301071354041c08301171364045cb5701172dc4045c0a501171204045c1ed01172d74045c7650117030c045c589011712545b440838062020e27480838852020e02f8083894a020e2a1808382f2020e0168083851e020e231808385aa020e2e5808396ba020e5ab80838eca020e041808b8e2e11c2041c42901071174041c76701070264041c13b01072b54041c40b16d1017e02f8b5c80ef0ccc03bc1ad0541017e04c805f805a017e02f807796b601de1f88077848e01de43480778fae01de1c98077806201de214807781fa01de231807788ba01de3b3807783ce01de0528077883201de34d80778e5201de3bb807795aa01de16a8077890201de1c780778b7601de0f6807796ca01de5ab80778dea01de2db807782ce01de12a80778c3601de04f8077849a01de0c186ce80bf00c402fc42900bf017c03bc09900ef00b403bc3f100ef091c03bc45d00ef1d9c03bc46300ef0e4c03bc0fd00ef079c03bc0a500ef106403bc69b00ef1ca403bc77700ef2b5403bc2d500ef120403bc38f00ef16ec03bc1ed00ef2d9403bcb5700ef0b3c03bc5b700ef059c03bc25500ef186c03bc09f00ef2b5c367405f8062017e045805f911e017e04c805f96d2017e538805f841a017e53b805f94f2017e3e1805f814a017e214805f81fa017e231805f80be01de240807783da01de2b38077890201de0f680778b9601de5ab80778a8601de2528077895201de061807780e201de5b2807780ee020e0738083850a020e00d80838df6020e204808384aa020e0ae80838b42020e34580838a660b3203bc1ed00ef042c03bc1b300ef0a6c03bc29900ef0a5c03bc5a100ef1bd403bc25502b9017e045805f911e017e0b5805f96d2017e538805f8f96017e106805f814a017e123805f89d2017e275805f8766017e16b805f81ce017e14b805f80be01de2b78077878201de20e80778a6601de292829a80bf05ac02fc08b00bf2da402fc7cb00bf00c402fc4e900bf029402fc42900bf223c02fca7100bf083402fc4eb00bf039c02fc10b00bf011c02fc24700bf2a5c02fc5f900bf0ecc02fc59b00bf190402fc2d700bf118c02fc39300bf149c012c297004b1174012c083004b0a6c012c6b3004b063c012c533004b017c012c077004b07a4012c22b004b1eec012c025041f0f24107c4c5041f0f64107c5a9041f0adc271420d81320836052820d87260836214820d8146083622c820d88de08365b8820d88c6083654b820d89260836220820d82aa083610d820d8df2))))) (q (q (q (ReplayFast.packedGroup 6 0x22e027808b809a022e01f808b96ca022e2b6808b82ae1252041c42b010700c4041c4350107021c041c57b01071f54041c6f701070764285403d803600f601e808393f2020e5ae80839526020e053808385f6020e0478083827e01ca01ec083007b00f4045c01b01172d74045c46f011701cc045c0e501170374045c0d501170b3c045c0f701171174045c42b01171094045cb650117280c045c79b0117026c093403d96ba00f6016803d807a022e3e5808b848e022e0f3808b81160276309809d890e071a045c0830117006c045c02d011700f4045c88f0117022c04ecadd013b1e6c04ec09b013b2ab404ec13f013b09a404ec7e7013b0bd4237408b81160276041809d805a027601e809d911e0276047809d87f60276237809d85ee02760f6809d840602760ce809d8fae0276564809d83b2171a047c1a3011f0684047c08f07f5022e00d808b805a022e01e808b8f96022e0f3808b848e022e018808b8116027604d809d885602764bb809d86ca021a04dca9515b5022e00d808b805a022e01e808b83ce022e045809b827e01ca043c08703a1022e018808b8f36022e056808b8856022e5b2808b809a022e24680878522042a041c02d01071ee45ae408184121a3203bc9ed0f3d01ce237807383da16da037c74300df03c4405406b84f2136a033c01b1f9901965b480658966019650180658856019630280658ece117202fc05f00cb00b4168405f90d22d72023c1b9008f20dc023ce0f008f1934023c775008f20bc023cfb1008f0824023c699008f09a4023c30f0391010e13c846e804b03c45ab401b805a006e012801b8036010e3e28b6880372da400dc02d0037026400dc02500371c0c00dc52b0037011c00dcb670037006c021c17b008702d4021c16f008705e4021c3b300872054021c29700872d74021c8690087146c021c6870087131c5b8401b808e006e5b3801b80be006e016801b804a006e381801b8a56006e0f2801b83e2006e03b801b8036010e0e8804380ca010e38c804396ba010e0218067838a019e10a806790d2019e3b2806780f2019e039806780d6019e04380678102019e5ad806796ae019e2e7806781e2019e278806e803701dc00dc025003707c400dc38f003700b400dc7030037079400dc1970037020c00dc01b00cf0b5c033c0bb16b9006e0cb801b804a006e067801b807e006e5ab801b96ca006e016801b8662006e3e7801b8e06006e0b4801b80ce006e309801b8366006e31d801b8902006e5ae801b886e006e5ad801b84f2006e07d801b81ce006e04e801b850a006a041c03f01072d5c041c0990107065c041c04f01070094041c1f101070e3c041c05f010700b4041c703010714ac041c1e5010701ec041c22b01072d74041c8690107146c041c765010702ec041cb5b01072044041c815010709bc041cad501072b5c041c5eb0107073c041c21f0d8901de2748077894a019e0168067804a019e381806796ba019e3b280678852150a023c025008f07c4023c04700cf1294033c17900cf1344033c1c700cf0e3c033c04f00cf121c0574047805a011e01280478e06011e295804783e2011e0338047808e01de38c807796ba01de3b28077892201de0378077832e01de05a81d080df0b5c240406780be019e0168067804a019e381806783ca019e03280678e32019e5ae806790d2019e28d806796b6019e5b88067832a019e0c78067842a019e033806f826e01be421806f85ae1202033c1f100cf03c4033c0b500cf2d5c033c04300cf019c037c06f0f4d01960168065804a0196299806596b601963dc8b5c80bf00b402fc02500bf0cc402fc1f100bf134c02fc4c900bf133c02fcb6900bf2d9c02fc7cb00bf011c02fc53300bf2d6c02fc7b916b9011e0328047809e011e0cb8047807e011e02680478322011e057804782f6164a012c02d004b0094023c04700bf2da402fc7cb00bf0fc45ae4047804a011e0168047808e017e123808a808f0294023c025008f011c02fc69516b9011e04c8047814a011e012804780ee011e5ab804780be011e2148047805a011e1c7804796ca011e04e80478116011e4478047808e020e0e780838c26020e380808396ba020e20c80838d36020e3eb808384ae020e30d80838482020e56b86ce808f00b4023c025008f017c023c077008f2d5c023c38f008f2d94023c08b008f10a4023c09d008f020c023408b87e22d72041c1b30107223c041cb5d010710a4041c46301070264041c0a501070094041c69b01071ca4041c7d701072a54041c4810107150c041c1ed01070dc4041c29301071664041c16d0b6d011e04c8047814a011e01880478852011e0858047808e020e14880838c0a020e3808083911e020e5ae80838832020e3eb80838e96020e12b80838e42020e11d861a80ef026403bc0a500ef00c403bc02500ef017c03bc42900ef136403bc03f00ef05dc03bc4d100ef074403bc61300ef087c03bc56900ef0a4403bc70100ef223c03bcb5d00ef106403bc69b00ef1f5c03bc23300ef095c03bcacb0e41011e309804795aa011e40f81e0804b017c012cb5b004b0094023c4d3008f1324023cbc7008f133c023cb69008f2d9c023c09b008f04a4023c533008f011c03bc03f00ef02cc0c040478132011e0238077804a01de5b48077885201de5ad8077978e01de269807796ce) (ReplayFast.packedGroup 6 0x176328805d863e0176152805d87b6017641d805d837a0176707805d8c9a01763ba805d905e0176216805d9dee017618c805d8646017632d805d9d960176339805d9d8e0176033805d9fbe017628d805d83260176346805d952e01765b8805d8e060176436805d866201763e7805d8abe01760f8805d952a0176240805d9c8e01760f6805d80ba017e14a805f96ca017e768805f8602017e779805f865a017e7b8805f80be01861558061828201862b280618eda01862ed8061827e018637e80618ffe0186105806182420186096869280bf0e8402fc02d00bf39fc02fc17300bf192402fc1a700bf362c02fc5ff00bf1b3402fce0700bf385c02fc65500bf198c02fc2a500bf2a4c02fc70300bf146c02fc05d00bf2dc402fcb6500bf3b4402fc43900bf211c02fc3d500bf0a5402fc78100bf1af4173403b80ae00ee284803b81e200ee00d803b805a00ee01d805f85a2017e01e8049952e012640e82d6807703c401dc01b0077223c01dc03d00772a5c01dc2d700772b8401dc8250077208c01dc8270bed005e00d801780ae005e5b48017802e00ee066803b817200ee01d804996b601260ba804980be012612380498a12012601e8049952e0126304804980fe018a01dcb5d00773f7c01dc0570077362c01dc37d0077005c01dc0cd007703cc01dcce70077193c01dc0b90077161401dcb690077006c01dc17500770bdc01dcfcd007700b401dce7f00773dc401dc03b00932d94024c42500930134024c4a100930fcc024cfb100931164024c12300932dc4024c86f009301ac024c04900c3108c030c09b00c3091c030c4f300c3021c030c061013b36f404ece47013b38840d8409b81e6026e026809b802e026e05c809b819a026e1f9809b884a026e22c809b96e2026e437809b805a0b42024c04907bd01ae016806b899e01ae264806b80a60b4201dc03b00d70d3c5b3403b813a00ee5b8803b814600ee00d803b96d200ee00b803b819a00ee05c803b813600ee035803b940600ee062803b81fe00ee454803b8076029608b80a581a2029606a80a5872a025201dcb710077280c01dc2f7007703cc01dc1150077066c01dc11f007700ec052c523014b0994052c0a5014f0fb4053c07503f1029606380a5818a029602780a586e604f2051cb690147280c051c0170147031c051c0c50147006c051c175014703f4051c0f901470e4c051c4d30147133c051c4c901470c4c051c1d501470af4051c15901471784051cb67014714cc051c1150147047c051c8a9014710d4051c4bb0147013c051c1ef04c9027600b809d81720276066809d96d202760ba809d8a96027604e80a38146029626780a58992029629980a5886a0296080846281470bdc051c01701470334051c0b90147152c051c10701470fa4231409d96d2027600b809d819a027605c809d81360276035809d805a0b42035c88f00d714ac035c86900d721bc035c31300d72dc4035c06b0a2d026e138801796d2005e00d801781e6005e17b80178136005e08480178006005e00b809d96ce027626983fa813703cc04dc59501372d9404dca03013710ac04ac0c915b5015e01c805780ae0256066809589fa025617b8095870a0256064809584a2061202bcb6900af03cc02bc03900af1f2c02bc05f00af2d6c02bc01b00af025402bc02d00af06ac02bc05701370d4c04dc09d01372d9404dc0a30137026c052c273014b09ac23240a381e6028e3e580a380be028e5ad80a3809a0fb204ec0f3013b00e404ec7cb013b017c04ecb5b013b006c04ec095013b00b404ec1ab013b015c04ec52b013b01a404ec09b013b039c04ec3ed013b0274051c371014706d414c409d81922b8204dc0f30137017c04dcb5b01370d4c04dc2f70137116404dc27901372dc404dc2730137119404dc76701370dfc04dcb3d01372b8404dca9707bd015e0648056812b28145b4403996d200e60a68039952e00e639e8039827200e601680398f9600e65028039835600e62958039807a00e65ad8039807202565b38095812a026e5b8809b8902026e0fa809b96ca026e30c809b8efe026e0cc809b8922026e1b8809b8b32026e2bc8462812b00b404ac1ab012b21bc5ae403981fe00e60a68039952e00e601e803996b600e60168039835600e62958039827200e614b80398e7a00e6078803981e600e62b98039813600e65b88039890600e63458039810600e62e28039890200e60c38039833e00e65b28039884a00e61138039821600e62cc803981ce00e601c8095853e025604a81b6813700b404dc1ab013721bc5ae408f85ea1202045c31100b1020e01f80b680c701d4231403d807a018e0458063848e018e3e580638106018e241806384ba018e240806383da018e00d8063805a018e5ae806383ce018e43480638992018e26780638a12018e031808f8406023e54a808f833a023e272808f815a096a031c4d300c72d9c031cbc700c7005c031c43b00c7018c13f40838116020e3e5808396ba020e0f3808389e6020e1238083807a020e5e380838266020e00d8083807a020e045808396ba020e26780838992020e26980838726020e5b88083954e020e3e5808383ce020e4348083848e020e5b380838d82020a045c02d01170b4431d40838a12020e5b88083954e020e570808395ba020e0d080838856020e0a580838106)) (q (ReplayFast.packedGroup 6 0xbc032ce4700cb2124032c23500cb1a64032cee900cb0dac77340358cbe391a017c673005f1ab4017c7611d9100ae0fe8208803300d400ccb5b00332d7c00cc06b00332da400cc031003300bc00cc02b00332a5c00cc01900cb091c032c5cb00cb2d5c032c05f00cb0134032c48700cb2d94032cae100cb0194044c72b01130dfc044c23b0113093c044cb6f0113000c036c61b03c1017e3488108806b091c01ac3f116b900be015802f952e00d2015cb6f0057091c015cb5f005700ac017cb71005f019c5ae402b848e00ae5af802b800600ae035802b887200ae7ef802b80da00ae710802b96b600ae7b8802b9c0e00ae18c802b9f9a00ae00c802b9cfe00ae5ae802b9c8e00ae0b9802b80be00ae32c802b8c9200ae32d802b834e00ae033802b832600ae346802b96d200ae7d8802b806200ae198802b8abe00ae673802b8c9e00ae065802b835200ae00e802b811200ae6c5802b848a00ae11f802b810600ae1be802b9b2600ae5ab802b835e00ae6d9802b877200ae078802b806600ae045802b85ca00ae70c802b9c2600ae038802b9c1e00ae32a802b8ca200ae1c6802b8c9a00ae331802b8cbe00ae34c802b8cba00ae152802b907600ae417802b837a00ae765802b885a00ae763802b8ce600ae423802b852a00ae173802b812600ae015802f805e02365b2808d9da20236189808c805f1094017c45d005f0f2c430402b837a00ae000802b885a00ae77b802b9d8e00ae07e802b99ce00ae136802b88d600ae1c1802b9dfa00ae1c8802b9dce00ae017802b8056025e6d1809785b2056a049ce4701272d74049c17301271924049c1a701272da4049c0310127339c049c64f0127032c049c1a901270074049cd93012736cc049c2e501270ee4049ce1901271954049c66301270a94049c0030127381c049c31901271964049c65b0127384c049c6510127197c049c83b01273b2c049c67301270df4049c1af0127022c049ce0f01271934049c65d012720bc049c42d012710e4049c04d0127121c049cb6501273b44049c5d3011b0824046c091011b36f4424408980da02265ad808996be0226018808980320226044808d81062d5a03fc56500ff3bcc03f406790de019a044c01303e101b65af806d807a2da2035cb5f00d7006c5b7401980322dba01dc42b0077109401dc14908a10066123801996be006600c803b85a200ee4378b5c806b01d45b44019811a0066044801996e200662a58019848e006600c803588c600d63fc8035885600d6214803596ca00d6123803585a200d619c803586e200d60a28adc80332d7c00cc27908e100360068b68802f031400bc3a70221004e02b8b6e80230ba4008c1a7002335f4008c1b90023364c008cdb300230f6c008c2e30f2d0036009800d96ca0036035800d806a0036070800d80220036006801781c6005e06c801796b6005e04c801782a6005e50180178966005e5b780178006005e01e8017839a005e002801784c6005e04b80178126005e00c801781e2005e00b803b807601b204cca97013300d404cc0e101332d6c04cc03d16dd025601e8b6e80ff0cb415540498f960126033804996de0126024803c806b00c401ac03500ff01fc04ac0c5022501fe03f8095806a02560098095812a2d9201dc24700750256501809596de025601880958216025609a803c80ff01ac03fc03100ff00d403fc01300ff2d9403fca0300ff2d6c03fc19500ff042c03fc42b00ff2b7403fc37100ff0a6c03fc29900ff14ac03fc06700ff10d403fc297106501b6501806d805a01b6381806d809200f2035c01b16dd004e21280138062004e009806b8a3e01ae0a5806b96b601ae5b4806b8f9601ae502806b96de01ae016806b803601ae01e806b809211c2027cf65009f11047b14037887200de2098b70802700dc009c14b0027147c009c013009f2d6c027c7d9009f072c027c613009f2da4027cb6f009f005c027c435009f0ecc01e401780ce005e024803c802b031400ac0f1002b02d41a64003800600565b480158062005600a8017802e013e5ab804f818e013e064804f80ea1fa200acb69002b00c400ac2f7002b00b400ac175002b0054027cb57009f031c027c03f009f18b4027c331009f10d4027c703009f044c027c283009f2d6c08140158f520056035801596d2005617b801582ea005601e801596b6005600a804f89e6013e3e5804f809e01b65b2806d80fa01b61e083de809f2da4027c175009f0bdc027c1d7009f2d74027c7cb009f1424027c099009f0624027c06d009f033c027c1f3009f0344027c395012900560ba8015831200565b4801589a600562678015899200560ea801596ce005601e801580da00565ad80158a66005603f8015848e00562468015886a0056294801596ca00560278015807e00564998015915200560e0801480ff00b4198406b805a0cc2033c47100cf00b45b740618f1e0182031c86900c706ac5b440618f2609a202fc0f900bf21b437f405d81920176703805d805a01763dc805d9c420176156805d9b7a01763e2805d96b601761be805d82e60176018805d99ce0176327805d819601760d7805d9b1601766d2805d88da017616e805d85ce017673f805d8c9201760d3805d8bfe0176366805d9c2e017632a805d8372017641b805d9afa01766c9805d9b660176171805d9c2a) (ReplayFast.packedGroup 6 0x1967b880659da201960bf806582e2019601b806581e2019601c80658186019603880658d3601961be80659b1601962d580659c4201960d78065811201960dc8065911e01961ed806580b2019641d80659c1e019632680658cba01964178065885a01967ef806580da0196032807995fe012a036cfcd00db2a8c0404065806201965b780658006019600280658b9601960368b5680570094015ce7f00572dbc015c06300572d7c015c0030057381c015cdbd00570154015c6490057069c015c0310057193c015cce70057032c015c1a900570074015c6cd0057385c015c3190057025c015cdb3005717b4015ce130057195c015c3230057196c015c331005701a4015cb6700572da4015c7cb0057362c015c37d00570224015c31f00570a94015c02f005706e4015c8370057383c015c1af00570284015c70300573dc4015ced100572d94015c00d00573bfc015c17f005705c4015c03700572d74015c51b005721a4015cb710057064c015ce2100571934015c079005700ac0324079804a01e65af80798a3601e65b880798e0601e6434807996d201e62958079800a01e60e1807981be01e6227807982be01e601d80798eba0fa2032c02500cb2d7c032c03100cb2dbc032cb5d00cb146c032cb7100cb01a4032cb6700cb018c032cb6900cb13d4032c1c300cb2d94032c71b00cb01e4032c76700cb3ec4032c00300cb381c032cdbd00cb193c032c33100cb1f2c032c37d00cb339c032cd8b00cb06e4032c83700cb383c032c70300cb21a4032ce2100cb1934032c19300cb0154032c64900cb069c032c0cb00cb06a4032c01d00cb025c032cdb300cb17b4032ce1300cb0224032c1af00cb0284032cf7100cb0034032ce7f00cb3f34032ceff00cb05fc032c17100cb00dc032c00500cb05f4032c14b00cb020c032c1e100cb0594032cb5700cb1d2c032c5e900cb17ac032c4b500cb3f7c032c0650d1901e65ae807996de01e60318079804a01e65af8079800601e670380799b7a01e601880798c9e01e6198807980d201e65b3807996d201e63e5807986fa01e667380799b1601e60dc8079906e01e670780798e0601e643480799c4201e632680798a3601e65b88079832601e673f807980aa01e63248079834e01e60658079835201e600e80798d9a01e670b8079863201e604b80799b6601e62f680799c2601e632b8079864601e632d8079811201e618f8079854a01e60178079835e01e6050807996ca01e67b880799da201e600680799dfe01e60bf807982e201e601b807988c201e62278079846e00ae7d8802b9c8e00ae32f802b907600ae32e802b905e00ae216802b96ba00ae549802b8f2200ae0158064804b2dbc012c2f1004b00b4012c2430675008e03d802380f2008e012802280c72dbc031c063012b00b404ac2f10129018e5af806396ba018e5b7806380d2018e5b3806383ba018e0588063881e018e295806383ea018e5b2806380c601ba011c023017902661958fde80d32d74034c06901332d7c04cc0990137026c5ab406996de01a60168068813705f404dc005013705c404dc08301370e9c04dc0f30137058c5ae409982fa02660bf80998236026606a809880d32d7c034c243095d015e016805788be015e02b8068813303fc04cc0f1022d025e6ca809786fa06ba04acb5f012b090c19d40938126025618581e481270d0c049c4f301270c2c049c3f101272d6c049c34301270c2c049cb6f0127000c049c09501272d9c049c105012703cc049c4f301270b44049c40f01272dc4049c06f01272a5c049c0630127120c049cb6501271094049c53d01272d5c049c7430127024c04bc2050ec501be5b8806f800601be037809796ae025e01f8097816e025e1c582ba812b13cc04ac095012f0fc45ad4095881e02565b8809589a602560798095812e025604a8432812f134c1fd40958006025654b809580de02560418b56812703c41ae408d80020632031cb6900c713cc031ca9700c70c4c031c09500c72d6c031c063011b2dc4046c06716b901a60418b5680c702445ae404981560126054804985fa0baa021c0c91c0d008e0f980ce80272dbc009c01300470bc4011c42b004710a4011c08d00472b6c011c3fd0047004c011cb6f00470234011c2f10047008c021c33b0087091c021c5d307dd008e0118b6e80272d74009c0430027004c024c3a700932d7c024c42900930234024cb6f00931094024cb65009301a4024c0f100932d5c024c04900c72a5c031c43100c7020c031c06316b501262158ada808710a4021c08d008710ac021c01300870e9c021c42500872d94021c0f100872d5c021cb7100872b74021c4bb00872a9c021c12500872d6c021c0050105004e04680138852004e5af801396de004e04b80138026010e5ab80438126010e212804396ca010e034804396d2010e0d580438092010e09a804396b6010e0218082812f2d7c04bc45f16d1024e0188b5e811b282c046c42516c90206040819281131944044c6530113387c044ce0f0113193c044c1b9106d01ae0a78b7080cb36f4032c17300cb1924032c1a700cb17fc032c6cd00cb36cc032c3b900cb3864032c08b00cb3854032c65700cb0c7c032c03500cb0aa4032c83b00cb06f4032c77500cb20bc032c42d00cb3bdc032c5e500cb3b2c032c69f00cb0c8c032c00b00cb))) (q (q (ReplayFast.packedGroup 6 0x12e01d804b9f9a012e5b8804b8656012e025805580aa01660078059842e01665ae80599c8e01666de805982e6016628d80598abe01663f0805981f2016607e805983ea016601b80599ee2069202ac0b500ab0ecc02ac74100ab00ac02ac04900ab2d7c02ac00300ab381c02ac17900ab2da402ac15300ab2a4c02ac5fd00ab362c02ac03100ab339c02ac0b500ab0ecc02ac83300ab012c02ac37d00ab0ad402ac6a100ab385c02ac31900ab36c402ac64f00ab06e402ac2e300ab384c02ac65700ab0c8c02ac65b00ab015402cce2100b3194402cc31f00b30a9402cc02f00b30ba402cc1a700b335f402cc00500b33f7c02cc03b00b33f3402cc32b00b32dc402cca9500b3006402ccefd00b33dc402ccb5d00b3391c02cc17300b3005402cc04500b31f8402cc65f00b3032c02ccdbd00b300dc02cc26500b320ec02cc02100b312ec02cc1bd00b3101402cced3011901565af803c80972d7c025cb69009700f45ad4049805a0126121804985e20f0a022cb69008b1424022c0b5008b05ec022c613008b280c022cb65008b1ef4022c487008b27e4022c9ed008b0d8c022c815008b09a4022c7d7008b0024022401d832e0076002801d838e007600e8124807700ec024c05b16bd00ee00d8b6e805739fc015c02d1d010096121801880472d94011ced10411007630982fa802b005400ecb6f003b0074011c023004b0bc4012c221004b2d7c012c4f3004b1c1c012c2d1004b019c012cb5b004b14ac012cb71004b2dbc012c06f004b2a5c048402396de008e04980238676008e23d8023805a008e29582d0803b2dbc00ec015003b077400ec031003b0bc41e1401584860062002cb6f000b001400ac01b002b016c5af400580d200165b3800596de00162698005800a0056012801596be00560068015800600560188015803a005600a8023884a008e1e680238462008e23e802396ae008e01c8023809a008e05080238216008e1f2802380be008e07380238092008e1a48023874a008e1cd80238776008e1da8023810a008e2e78023847e008e05f802383a2008e08e80238426008e1f08152802b01a400ac063002b2dbc00ac025002b007400acb69002b2d9c00ac4d3002b07c400ac023002b1f1400ac04d002b0054015c0bf00572d74015c51b00572dc4015c1190057131c015c3d7045500765b4801d96de00767b8801d80c60076012801d96be0076001801d9c0e00766de801d80aa0076324801d834e0076018801d8c9e0076673801d819600760d4801d803a00ae04b802b9b6600ae2f6802b9c2600ae73f802b9f9a00ae0bf802b82e200ae01b802b800a00ae0be802b96ba00ae06a802b805600ee5b8803b80ce00ee437803b95f600ee086803b8f9600ee0ce803b8fbe00ee710803b810600ee328803b87b600ee5ab803b907600ee038803b82c200ee103803b804200ee7ef832a80570094015ce7f00572dbc015c06300572d7c015c0030057381c015cdbd00570154015c6490057069c015c0310057193c015cce70057032c015c1a900570074015c6cd0057385c015c3190057025c015cdb3005717b4015ce130057195c015c3230057196c015ce470057198c015c2a5005700bc015cb5d00570354015cb650057280c015c02b007701a401dcb6700773dc401dced10077134c01dc17f007705c401dc0370077001401dc0190077019401dca9700772a4c01dc4df007701cc01dcfdf007707b401dce210077194401dc3db007720ec01dc079007710ac01dc013007700ec025c41b0097020c025cadd0097362c025c0e700972d5c025c37d009703c4025c0c3009706bc025c1b900970164025ce0f00971934025c65d009720bc025c42d009701ec025c46100971d9c025c3bf009701b4025c88f0097012c069407b80d201ee5b3807b80c601ee050807b83da01ee5b7807b89a601ee5ae807b81aa01ee039807b801a01ee227807b889601ee2d0807b813e01ee359807b853201ee0bc807b8dfa01ee28e807b831e07aa03cc06500f32dbc03cc06900f32d9c03cc02500f32d7c03cc06300f3134c03ccb5d00f3035403cca9700f301cc03cce2100f33f7c03cc4df00f339fc03cc00300f3381c03ccdbd00f3015403cc64900f3069c03cc03100f3193c03ccce700f3032c03cc1a900f3007403cc6cd00f3385c03cc31900f3025c03ccdb300f317b403cce1300f3195c03cc32300f3196c03cce4700f3198c03cc2a500f300bc03cc55f00f300ac03cc0fd00f303e403ccf7100f3003403ccfcd00f33bfc03cc17f00f305c403cc03700f3117403cc46300f3070c03ccfb100f30f3c03cc5a100f3168c03cc59f00f3064c03ccfa700f31a3403cc69900f301e403dcb5700f700e403dc37d00f7362c03dc1a500f7072403dcda500f708f41ce4079804a01e65af8079806201e600285ca80cb2d94032c02500cb2d7c032c03100cb0014032c4f500cb08dc032c72b00cb019403cc5cb16ad01965b7806580560196012806596be0196018806589ea01965b280658e36019673f806580c6019600180659c0e01966de806580aa01963248065834e0196327806599ce019606580658352019600e80658d9a019670b80658632019604b80659b6601962f680659c26019632b80658646019632d80659c8e01963318065854a0196017806596ba019606a80659406) (ReplayFast.packedGroup 6 0xdf4004c2b500131b34004ce1700130c64004c65500130c8c004c65b001300bc004c42d0013008c0104007800e0026004800b96e2002e4378b5c80132dbc004c00b0013003c004400b800e002e5ae800b90d2002e5ad800b800a002e5b7800b8006002e00d800b8062002e009800b83c6002e22c800b96ae002e25b800b95b6002e17d800b824a002e35a800b872a002e0e980b68013001c004cb5d001321a4004cb5b00130014004cb6f0013000c004c02d00130064004c01b00130074004cb690013002c408400796d2001e5b780078006001e003800996ae002607880098012003634d8b5c80132dbc004c0030013001c004cb57001303c4004c811001300b4004c01b00130b44004c7cb00132d6c004c00500130024006cb5d0017002c006c6b5001b2d9c006c2f900a900265b780098006002601680098036002616880098f9600265ad8009848e00260a980098a1200265708009800a0026003800996ae0026078800982aa00260388009902200265b880099546002613480098012003603e800d96ca003617c800d8fc22d72003cb6f000f000c003c02d000f006c003c2d1000f1f2c003cd8b000f00c4003c075000f02c4003cdbd000f3dc4003cfcd000f381c003c02b000f339c003c007001b29dc006cae1001b003400bcb5b002f388400bc37d002f193c00bc5cb002f0ad400bc2e9002f004400bc1e1002f062c00bc04f002f116400bc1a7002f20ec00bc21b002f032c00bcb71002f35f400bcaa3002f3f7c00bc021065500365b7800d8006003600d800d805a0036168800d800e003653b800d95b600363e5800d8062003601f800d82a6003603a800d848e00362d8800d810e00365ae800d8406003634d800d825e0036129800d800600363eb800d8752003610d800d84d200360a88704800f2dbc003c02d000f000c003c2d1000f1f2c003c031000f00fc003c153000f01d4003c703000f091c003c0b1000f0034003c041000f2d74003c007002f021c00bc203002f1f5c00bc69b002f0e2400bc0f1002f009c00bc0d7002f005c00fc705003f0ef400fc125003f07ec00fc143003f134c00fc01f00531ecc014c1c300531174014c1db005300a416340078082001e723800796de001e01680078036001e001800785a2001e3e580078062001e01f800782a6001e6c5800780ea001e05880079b7a001e7b88007848e001e7e680079c0e001e015800799ce001e5ad80079c42001e1be80078c9e001e2e58007806a001e0778007809e001e22c8007800e011602980458d5e01160d8809880831d9c020c07508b900d603a8035803a00d62e580358a1200d60aa803588b201aa013cb6f004f03c4013cb57004f0314013c01b004f00c4013cb71004f1734013c853004f10ac013cb65004f0104084400b806a002e0058027804e01163eb8b5a801700d4005c045001739fc005cb6900170054005cdbd001700c4005cce70017362c005c17300171924005c1a7001717fc005c439001700ec005cfb100172a5c005c04300172dbc005c00f00170094005c7e100171f7c005ca9300172a54005c7ff00171fec005cf7100171f5c005c38d00170644005cb5b00173884005c00b008f071c023c005008f0df4023c64f008f0044023cefd008f184c023c265008f35f4023c0cb008f20ec023c059008f131c023c193008f01f4023c791008f2d94023c699008f0e54023c077004101160168b6e806b2d7c01ac04916dd002e5b7800b9b16002e5ad800b86fa002e15a800b82e6002e324800b834e002e6be800b9b26002e6d9800b85ca002e1dc800b9c32002e34f800b9c42002e32a800b8646002e5b4800b802a002e6de800b8062002e673800b8c9e002e0dc800b906e002e70a800b8ca2002e18f800b801600d601a8045855201160178045804e011602180459c1e011632680458eea01161538045952e011621c8045800a011601d8045805601164178045804a01160078045885a011602280478fc2011e3ef80479526011e54a80479ee2011e1c6804784ca011e345804780fa011e5b280479da2011e25d8047808e012e3c88192804f00c4013c005004f00ec013cb69004f0094013c045004f1f84013c7af004f0bec013c2f9004f0994013cb65004f0a14013c04d004f07fc085400f96ba003e0b7800f82f2003e025800f8ad6003e024800f96be003e001800f96d2003e0a9800f9526003e2fe800f952a003e05a800f82f6003e419800f8766003e703800f8632003e018800f99ce003e00c800f8056003e01d800f9f62003e6c5800f82e6003e00a800f83ce003e1b1800f8fc2003e324800f9b7a003e5ad800f9c42003e01b800f834e003e013800f800a003e1be800f8c9e003e2ff800f9c2e003e132800f8376003e0dc800f8196003e022800f8022003e32a800f863e003e41b800f835e003e41d800f8646003e005800f854a003e707800f88da003e0de800f805e003e326800f85ba003e3ba800f85ce003e417800f9d8e003e7b8800f9c8e003e14a800f908e003e34c800f8f22003e0c9800f90de003e24a800f954a003e02c800f95ba003e007805b837e0c1202cc4bb00ab07d45b2404b82f2012e024804b96be012e001804b96d2012e0a9804b9526012e2fe804b816a012e7ef804b952a012e0bb804b9066012e1d9804b8062012e703804b8056)) (q (ReplayFast.packedGroup 5 0x3f4006c0f9001b3dc4006ca97001b120c006c439001b015c006c083001b362c006cb57001b022c006c089001b3ec4006c0f1001b00cc006ce0f001b0c7c006c38d001b0a94006c02f001b003c006ce21001b0044006c64d001b20ec006c775001b06f4006c82f001b0004006cec7001b10b4006cef7001b004c006c00d002f1e4400bc193002f21bc00bc4bb002f0eb4047400d9f620036006869880272d94009c0ed002704fc009c46b002712ec009c6990095003e5b7800f800e003e54a800f8076003e54b800f90d2003e3eb800f815a003e09f808e801b362c006c011001b1934006c83b001b1dd4006c82f0011000e5b7800380060036016800d80160036003800d952e0036018800d884a0036006800f8f96003e01c800f80ce003e1f8800f96ae003e5b8800f96b6003e24185ca801b0134006cb6f001b00b4006c55f001b3f7c006c03b001b3f34006c00b001b3dc4006c025001b003c006cb71001b0cac006c00d002700c4009c42500270134009c10b0027052c009c0070027010c009c015002736f4009c17300271924009c1a70027362c009c5ff00271b34009ce1700272a54009c02b002703f4009c0f900270c64009ca970027339c009c64f002702fc009c37d002703a4009c0cb00271abc009c1bb002706e4009c1af002700f4009c837002711b4009ce210027383c009c2dd00271954009c01100271934009c2e700270c8c009c31f002720ec009c31b0027196c009c2a5002706f4009c82f002700bc009cec70027004c00bc847002f0a5472340139ec6004e7b28013809e004e01b8013936e004e2e5801381a2004e3f080ea801f2dbc007c025001f001c007ca97001f0034007c68b017d0036003800d952e003601e8b5a801700ec005cfcd00170094005c0070017010c005ca97001700c4005cce700172a4c005cb6f00173f7c005c02b001700b4005c70300170cc4005c7c500170794005c7c300171f3c005cd8b001736f4005cb5d001705cc005c869001721bc005c86d00170174005c64900172d6c005ce2100172dc4005c1930017069c005c64f00170df4005c68d001717fc005c0cb001706e4005c011001720dc005c83b0017383c005c64d00171dd4005c82f0017002c006c68b0181002e723800b9b16002e0b9800b8c92002e0d3800b8bfe002e366800b9c2e002e32a800b8cc6002e152800b837a002e216800b9dee002e18c800b8cb2002e32d800b805e002e1be800b835e002e6be800b8872002e7b8800b96ca002e768800b8012002e011800b9072002e030800b88da002e2ed800b85ba002e760800b85ce002e76b800b852a01fa004cd8b0013) (q (ReplayFast.packedGroup 4 0x654a80019526000601580019fbe000601d80019f9a000600580019ee20006021800186320006018800199ce000600280018c9e00061be80018196000634480019afa00060d78001812e000636680019b6600061dc80019c2e000670980018cae000619180018cb60006006800196e2000615f800190de000625d80018d1a00063758001827e00061328001824a00066c580018fc2000604580018112000619580019c1e000618f8001854a00060178001801e000671080018022000632680018012000641d80018eea00060278001837a00064178001810600060008013885a004e5ab80138bba004e77b80138066004e07a801385ba004e17380139c8e004e0288013852a004e13480138602004e3c08302801f001c007ca97007900266c58009806200261be80098c9e00260038009952600260158009808600266738009802200263268009907600263ba8009905e0022006cb6f001b00ac006c007001b010c006c015001b36f4006c173001b1924006c1a7001b0df4006c689001b1b34006ce17001b0c64006cd7d001b00c4006cce7001b193c006c0cb001b025c006cdb3001b0ee4006ce13001b195c006c323001b196c006c1af001b0014006c003001b2d94006ca03001b00b4006c55f001b2a54006ca93001b00ec006c00b001b) (ReplayFast.packedGroup 2 0x5b78001800a000600080038486000a002c2f10005000600083c280072d7c000cb6900032d74000cb6f0003001c000ca9700030004001c03d16b50006001800196ca000650180019da200060b980018c9200060d3800196de000600a80019b7a00060168001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11200000100000000112000000000000100010002100000000500220102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11200000100000000112000000000000100010002100000000500220102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11200000100000000112000000000000100010002100000000500220102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 41, 45, 56, 58, 92, 97, 112, 128, 181, 184, 188, 224, 249, 252, 256] 0x11200000100000000112000000000000100010002100000000500220102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)

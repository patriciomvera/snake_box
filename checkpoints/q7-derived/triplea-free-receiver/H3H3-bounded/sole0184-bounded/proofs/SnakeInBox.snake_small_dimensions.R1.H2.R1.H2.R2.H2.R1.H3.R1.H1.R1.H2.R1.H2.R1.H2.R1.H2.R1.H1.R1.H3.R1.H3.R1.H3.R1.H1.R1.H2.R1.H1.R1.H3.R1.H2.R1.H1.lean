import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231c44849)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x10f19b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14624c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ca38c32863)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x1622a453829) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1e234464851)) (.fork (leaf 0xe21b434831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17e2dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ae2644b817) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 100 [99, 68, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x1762cc51893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x10a20c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788e1)) (.fork (leaf 0x15229c51887) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19a27446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb8569236)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219424829) (leaf 0xd159b244)) (leaf 0x3883906a0cc18a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29446885)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc3a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1622a444829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc057923a)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ae35469853)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19626c4788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb55632c4)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x820f41081d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1f23d46c879)) (.fork (leaf 0x13225c4a819) (leaf 0x124641274))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xcdd94242)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c2344678c9)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a454869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1847012aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11d633270))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a)) (leaf 0x1fe2fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1be35c698c7)) (.fork (leaf 0x10a175) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2a453887) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1622444788d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbad6e238)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf21a42c849)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x123896)) (leaf 0x1ae32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 3 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1d234464849)) (.fork (leaf 0xfa1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1de39c718c7)) (.fork (leaf 0x12a22442883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x6604c)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe57523a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x10e1d1)) (.fork (leaf 0x1e21c428831) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c4688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb3d60234)) (.fork (leaf 0x16e29c4b837) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1c237c4f85f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13225c0c817)) (.fork (leaf 0x1622b45588d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121812)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15222443885) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc708df)) (.fork (leaf 0x1ea2d459835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9a11406805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744a885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15e2a453827) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c2d6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xa213424845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1762744d893) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xd259d338)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43b859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11e88c)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1e43a855) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a24446885) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11b806)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x122814)) (leaf 0x19231442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc34831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x112a23)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea19431825) (leaf 0x120810)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x42004)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23b468871)) (.fork (leaf 0x340580a012223044010) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b454891) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17626c4981b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246)) (leaf 0x19231c43847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1a232462889)) (.fork (leaf 0xfa1c43686b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1161fb)) (.fork (leaf 0x11519b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1e2304588a9) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xc3)) (.fork (leaf 0x15229c44829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e238468851)) (.fork (leaf 0xe21a428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15a29451885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x111189) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1322540c815)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e25c49817) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(bitC h 3 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1c437867) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x10d1b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9211404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2344280d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb8d6a2d2)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649490))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xd1d9c336)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a87d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c236464899)) (.fork (leaf 0xf21dc34859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc157b2f4)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1aa34c49853)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb65652c8)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1da2b45288d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023e46c879)) (.fork (leaf 0x13225c44819) (leaf 0x124e42482))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc36831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1922a444885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x119882)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x10d1f7)) (.fork (leaf 0x10e195) (leaf 0x11de34466))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc7d8830e)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1e43b857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e4708c1)) (.fork (leaf 0x1ce2a453827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23bc68871)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f2dc)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe21b42884d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xd45a1246)) (leaf 0x1ce32463887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 3 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x18a25446885) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19231444885)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10c177) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1d22a452829) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1121d1)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb45612c0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1151df)) (.fork (leaf 0x1fa1f43d875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13a844))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xccd92242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1de37c6788f)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605408))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a25442815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc5d84306)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x15e27c4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11c808)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x19231c24847)) (.fork (leaf 0x1de2bc5588f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xd2d9e33a)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1a23346588d)) (.fork (leaf 0x1de1c43786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x11e22443883) (leaf 0x131832))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x17d6f32a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e43a869) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10815f) (leaf 0xc257d23c)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215424819) (leaf 0xb7567236)) (.fork (leaf 0x17e2ec5989b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x16e2cc1b833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644a819) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd0599244)) (leaf 0x1aa33462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 2 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c234464891)) (.fork (leaf 0xe21bc28831) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ee2dc59897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1181f7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240)) (leaf 0x2023045f841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e234458871)) (.fork (leaf 0x1a626c4a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23643c859)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246)) (leaf 0x1a232463849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1d2344648c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1141fb)) (.fork (leaf 0x11419b) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1e22c456831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a626c4b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1e238468891)) (.fork (leaf 0x1e21c436831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x420740c815)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16e25c49887) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcad8e240)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1c2364688c9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x3205404805)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc3d8023c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x15229c51827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb85692d0)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x820fc1e83b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd1d9c244)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 2 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1da1c43684d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1d232454889)) (.fork (leaf 0x1762d459833) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225449885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1b635469853)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb5d642c6)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023e474879)) (.fork (leaf 0x1b22644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xce595242)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e2384688cf)) (.fork (leaf 0xe21bc36851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x119802)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc758730c)) (leaf 0x37c3f85f8ba16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1e43b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229c43827) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x114a27)) (.fork (leaf 0x1a22444788d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbb56f238)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd3da0246)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1a232444849)) (.fork (leaf 0xfa1c436865) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023f47d87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15229444885)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108177) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x70060)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbed7623a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1101d1)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb4561234)) (.fork (leaf 0x1ee2dc53837) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a879)) (.fork (leaf 0x16e25c43817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x121892)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 100 [104, 68, 36] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15226444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x1ea2d452895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x6a0940a805)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744a885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4788e1)) (.fork (leaf 0x16e2a453887) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13e2444780f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xba56d2d8)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5588f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd2d9e244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc51893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23846c859)) (.fork (leaf 0xf21d434859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16a25449885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc1d7c23c)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29442825) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b886)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x13225444819) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x122894)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e2384688c9)) (.fork (leaf 0x1e21c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb155b2b4)) (.fork (leaf 0x16e2cc53837) (leaf 0x188709610))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1141f7)) (.fork (leaf 0x16e2644b887) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x120890)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc33837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x4e01c)) (.fork (leaf 0x1d22a4538a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1e23a468871)) (.fork (leaf 0x1a625c4a893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x17626c4581b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xd4da2342)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11a22442883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1b235c64899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x18210418821) (leaf 0x64048)) (.fork (leaf 0x1d22a453829) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a62cc4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x113189) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11a884)) (.fork (leaf 0x1ee2dc53897) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3846f85f)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a2540e815)) (.fork (leaf 0x1131ab) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xcbd90240)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1c43784f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e4708d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x180efa2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11221404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc458123c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb956b2d4)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a26c4988b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xd259d244)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47687d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e43b869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1161f5)) (.fork (leaf 0x13a25449885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e80c)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1e43a865) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb6d662ca)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfa1d43685d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe21a418829)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23a46c879)) (.fork (leaf 0x1b22644b819) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xcf597242)) (leaf 0x1aa32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e2384688cd)) (.fork (leaf 0x1e21c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb0559232)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1111f7)) (.fork (leaf 0x16e2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc8589310)) (leaf 0x1121bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ce2dc53887) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c476871)) (.fork (leaf 0x1a22c44888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd45a1340)) (leaf 0x1ce32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1c43684d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a2944a885) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a25446885)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x115623444))) (.fork (.fork (leaf 0x10915d) (leaf 0xbfd7823a)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1131d1)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15626c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3685d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d474879)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1fc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a464869)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0xb21240c809)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc6585308)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b235c69897)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4708c1)) (.fork (leaf 0x16e2a453827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c888)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe21a428849)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x123816)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc608bf)) (.fork (leaf 0x16e2cc49833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1b235469895)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b226444819) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244)) (leaf 0x19a31442845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1c234464851)) (.fork (leaf 0x1e21c437831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212423845) (leaf 0x3205c0a813)) (.fork (leaf 0x1762ac5188b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e2644b817) (leaf 0x139842))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x400608bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5d03a)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a625449883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1e2304588ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10f1fb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xd55a3344)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x960128125865a04961988125805a049619581258602049661c812581c2049660c8125986e04966118125984204965d08125976604965e1812597a604965f48125980604965f1812597ca04965ec812597b604965e88125978204965d88125973e04965cb81259732049609283338c0e29ea070c02d01c30ca4070c32f01c30cb4070c33101c30c04070c32b01c3009c070c0e10667053c199cbe706672ddc199cc0106672e34199cc1b06672e84199cbfd06672ecc199cbe306672f0c5e9402d805a0cce1958bd4805b00b4199c301178900b6198802d805a2ed2198c32d06630cc45d2432d865a0cce1978b8e865b0ca4196c32d16f90ca6193832986522d82193cb59064f0bc45ad414f829e3022012c025064f0cac193c301064f00b4193c331064f0cbc193c32d064f3074193cc1f064f3024193c027064f3004193c0e1064f2f9c193cbd5064f2f14193cbb5064f2e94193cb8f064f2dec0a7cb6d029f2ac45b740e1981203865ec80e1958a2f6a013cc09004f2fbc013cac917e100960138025866200960168025865600961808025865e00961948025980a0096603802597de00965f88025829e00965c78025974a00965da8025978a00965ea802597ce00965f4802597b200965e98025978600965d98025974200965c68025804a03865b080e196ee03860708b6c804b2d64012c02516b5053e196814f8652053e5bd814f96fa053e5b7814f96c2053e0a78b5a804f0c9c013c32b004f0c04013c02d004f0cc4013c32f004f0cb4013c329004f0c94013cbeb004f2fb4013cbd9004f2f54013cbc5004f2ed4013cba3004f2e94013cb97004f2e3c013cb7b004f2df4013cb6d004f2d8c013c02706672d145a54331865e0cc61988b90865f2e14197c2ff170d0c9e1958327864e2f5a195cbc90657000c5e5432786020c9e1938bc686032ee4180c30117750c9e0168327864e2eda016c335005b0cc4016cba7005b2ea4016cb97005b2e44016cb85005b00b45c34327864e0cae19a8baa864f0cac193c32717290cae197832b86562e0a197c333065f0cbc5b54333866e0cce1998b56866f3d6c19bcf5916850cd6193833586622e4a193c32b064f0c9c5c0432b865e0cae1958b68865f0ccc197c32f16a90cce7ac83339eae2d02198c32706630cb45bf432786560c9e1938b6686570cbc195c32b16a50cbe7ab832f9eaa2cfa196c327065b0ca45b2432786560c9e1938b5086573d54195cf5316790ca61938329864a2d3a193cf53064f3d4459d43259ea20c967a78b3886430c8478643239e160c865468f068017002c6e5431f8016372218ec00b1b8d0c560058dc48627370c005ca831b7d0026004800b960a002a187c009061f2c0c00540078012001e580800a800b0014003cafb000d0c2e002830b95f2001a184c00506132bdc003430780120c1e569800a80070014001cac1000d00060008003957a000a182c001060b2aec001430380020c0e55c800286030004180cab700050bfe00082ff9566000a178c00105e32ab400142ef951e0bbe5428a9e85cf2a34173ca8315390b9654282e5951e2a6a169ca8305a72a3454c42cd9282002a164c93f00150b0e49d800a858324dc00542bf926a002a15dc90b00150ae6482800a856f240c00542b59202002a159c8f100150ac6477800a855f002c157c8ed00110ab600582ad91d6002214ec00b053b239c0044295915a001a148c8ab000d0a16454800684f3229c003427790ea001a136c873000d09ae438800684cf21bc003426590da001a12fc869000d092e4328006845b2184003421790be001a108c0070423216c002420f800e083e42c80048417001c105c85700090826003820990a60012101c82d00050806413800283d71bc400141e78dde000a0f2c6ed0005076e375800283b31ba400141d58c6e002a0e9c63500150746317800a839f18ac00541b18c52002a0d7c625000506a63118002834f188400141a58c3e000a0d1c61d000506862c580068337162400341978b06001a0c8c581000d06362bf8006831315f400341858af6001a0bdc571000505d600181758ada00020adc551000505662a7800282af152c00141558a92000a0a9c525000505462908002829f147c001414d87fe00220a5c3fb001105261fc800882870fdc004413f87ea002209ec3ef001104ee1e4800882730f1c0044127878a0022091c3c1001104861df800882330ecc004411387620022088c3af0011043e004810f8756002a085c00902170ea40054109801204261d1800a820b0024082c3a1001503be1bd800481cb0ddc00240df86ea001206dc3730009035e1b88004819f0db400240c986d2001205fc3510009026e1a6800481330d2c00240978692001204ac3450009024e1a1800481230cfc002408f86720012046c32f0009022e196800481130014044c32b000d021e0028087864e001a042c3050001020e17f8000810306a40004079834e0002039c1a3000101be0ad800880db055c004406b82aa0022034c1530011019e0a8800880cb053400440638296002202ec1490011016e09e8000809f026c002404b81320012023c0970009011604a80048087024c00240418122001201fc08d000900f60428000807701b4000403980d60002016c067000100960228000803f01040004015807a0002007c0390001) (ReplayFast.packedGroup 6 0x1046208853787961b5a297c0b10a5f034407f4529951614a641885259182236a291c0a103f10f461f183d187a22a1a086c10d0a470454169452184721486025823c82ef05dc290c17305cd02c628480b181fa02c655f80b084e706dc0fd426984d209ce13985219502147e3cc8a7c813f030c04fc09f020d1476536851d92a6286a28ac11b0a2b047c16945139516144e46d851384be235a17dc2fb0a272bac17b447f94f611fe096847f958604ba1deca79077b14641decb0d0a25062e23f818b935e29f20c3c1870317062c1de42f385e62a220bfc17f05cd143e1af82d28a1b027c058c0b105a513164f684c5898a2a4a17ac2f51511142e285850d954a00da23fc47f1521142e53c850b807e142e0238030826b04d453d45058116141202aca7900ab00fc02ac04700ab015401b450981fe14265518102843b087453e44a5894a2a42283c6470dad14165448505854a0bca281c29905e513ee54984fb84c213ee23b83c089f3222c27cc87f05c904ae53d812b8c2604ae5878610815704ac53d409d8156027604e82d289e3100407e44ed952613b64f584ed8f1e13b652c8a4e89d32a04274c1ab051d0b161628a8689cf235c545421b843629f2272c96d09cb25c417744e38bc6138e2f68a9689b3096c14743f18cbe0fc226bc55309af156c54b44d58ace13564ae86d6899f20ec267c83f0895132e54084cb94ee132e37f87be89932a2c264c8d709932ca446f44bf848a12de12d828c895b0c4422543f5835a0fd2250c45508a1127e0af849f82d211521b2c365150d086610c8a7c893b199424ec6f50d3d00ce53c8033955200ce0198a78890f121c7384485890a3b3a24cc4871ce5125e2438e7489271214768448994f612262f88610890f39ac243c30b1cd912167648485861e3b2a241ca7d0907098410c446d94fa11b6130846c885310a4744448188523a2a238c4291d1911be778846f88563bca236c477043111ae53d846b8c1a11ae308846b849611ae0c482e488d3001c1de446381de0b4a22ac41f08ab105c173443f8b3210fe2d782e48443088453e443b861210ee22c833c882b1b5c20ac6e1082b0b0420a443788b607ca212ca93084b13d4212c425086f107c173443388a610ce56b844e85970b2c543435d906a235a1aac35d06ab0d54169442f952610be048842f812613e20bec66f02fb05f453e442d836e07f2214ce8308530014742442589ea10960a184f88847257450d441d917e0b9220dca4d1525105635582ee827704ec173440180aa100629b8a7887ff257c1ffc413151104fe09f83ff829611421fec45107fb2bd422643fb84ee0fee0c282e487f329f41fcc75507f31d3c1fcc70b07ef09dc17243f5836a0fd6323869e87e722cc17243f18cda0bba1f7c9e914990fae12a83eb84e20d3a1f0c6ad07c31adc17743df85160f7e571828887bb20fc54543db87160f6e46b83db906a2a221ebc0a903e50f461f283d187ce0f3629e86968797159c54443c9815e03f21e3c64b078f18f417743c589f62a4a1e1c30f05cd0f0627c8a92877f1efc54043bb8f7e2a02167c2cf150d0ee654083b9835a0a3a1dbcf4d1eb900060008e44876b000472143b3800239021d8c0011c7d0cee19d8d0a875f0cec68443ad8676341a1d5c33b1a090ea619d8d02874f0cec6804025804a326a198c33119050e961988c8087470cc463f43a1866231f21cfc33118f50c0e1818c60873b0c0c62f439b860631721ccc30318b50e3e1818c58805b00b4627438d805a3132196c32d18610df61968c2e86530ca45fd437b86522fe2059c0b317bd0de60598bdc86570cac5e7437786562f32180c301177d0dd61808bbc824b04945d74335866a2e721b9c33517350cbe1978b8a86e30cbc5c44327864e2d7a1b7c32716b90c961928b4c86db0c945a5436b9e9e2cda1b4ca8f13f50d5e54287e286a32a34244434f8f8e2a0201bc03714f1087e10f8a7c869b20ec545434b8cba0d2e33382ee86932a041a4c24d05190d1e068834781520d1e1ac8102868b198c1a2c67505dd0d0e14c82c4868327ac50f433f883a0cfe21282e6800338e4000c0011c750cee67e833b860a33fa070cd1d01c3070c68f402d865a00b661a802d805a038219cc0d30673035419cca7d06730b4c19cc5cd066f0c24172432d86520cb61968336805b0cb4016c02d18050ca6059832986522f82196c329065b0cb45f240b397b202ce5ed80ad815a02ce53d80b38b5a02ce0598a78866f2ffc19bcc15066f305c19bc02717f10ca6194833786562f42194c329066f0c045e04329824a0ca61948bb0824b0cd4092c125173d0cd65cb8335973201fe03f83358ad229ea03fc07f066b159453c4025866200960128c84866331dc198c30718f10096012833198ce31d2012c303004b0094631430398aa0c0e1818c56804b0094198c32d066300b4198cc510663314c198cc3b066330f4198c331066b2f8c19acc03066b038419acc3306673084199cacf184503860708c18866330f4198cc3b06632f64198cac717b500b6196802d805a2fa2196c32d06630cac5e9432d865a0cc61808bc2865b0ca4196c33117650096092802486530494194c32d174104960928329865e2e32092c329024b0c9c092c325024b2ddc092cb79024b2db4092cb6f024b2d7c092cb4b024b2d14092caa7168d)) (q (ReplayFast.packedGroup 6 0xeb61d6849887570eac24343af9cba185a1d6ce5b0c350eae72c8586875318842fd43a78c4618721cfc6250c3d0e3e31a863284bb18dc12e43799aa618e219dc33b0bf90dde1d7862c86eb0eb431743738756190a1b8c3a90c890dbe2c4836f99ce0e9a195cc69073d049661f838e81670494059430186020de2092c12506550c061b78376824b0494180436f86ea0dbe5d6836f86e60dbe5b8837086d70dbc1b5c36b16911bb62eb8a868dd70d7c375ca7d0dd71974375c3590dd70b4c375c1bb0dd7125410e45c78b8e29ea333c53d0ccd158618485608b7f09042df45d58a7a17520c3c007030d12fe0da850689471efc54042ff89462a4217dc2fb151100de25f8a80806700cc01b407185fe01c2201c009080513d627a8a928dd31f145404305860a1bca373c7c315010be617c8a888dcb128c54846dd8c2629ea018c03114f11b363a78a7c8d871d3453e46c18eae29f235fc75514f91af63a88a7c8c1f183c53d46bb91be2a2a35cc8db15151ade4708a8a8d632374545435183160d4231dc3070c750ce606283388d5b0c3c48946a7861621f2293c2f10a4d13de27b8a9289fb13f45494695800e23f2145c28b15010a3e1478a80894f129c54844ab89562a42144c28915010a361468a808c23184453d460d8c1a29ea28cc51914f1145e28b8a78826304c453d4133826629ea17bc2f715110cf6184833c825b04b453d469391ae2a2a01ac03514f100be0178a788d23203c543468f901a2a1a15dc2c305751a363098a7a8d1706f4345c71914f9044608882e68d132a2c344ca1f0d1328c4470447f94f611fe1c5847e8d0b02840814681903e2a2233bc0af0ce7014c07e466f907625fa334c9250cd3246c17746678802199e29a8667813e29e232ec0c30cbb034416946598612219a1a1ca8706870d8406bc31101af014c1a140c98192035e06b82fc8caf2a4432bca930caf11dc32bc3c50caf10e425546539522194e23b84a885770aec2de447987e21a7a0c5c4790315193e5358a1a86070c0c5b945898b123442322c5891a25190e2c48d148c8335a46b6463f9ad235ba31ccd691ad518de6c88d948c6b36446cb425d84ba3692319c25d1b4d161e2c38e648c633a3c74945858b0a3b122c1c5831db116062c08ee28afb15f478a456b8ad63c7a2bfc57f1e6518be2c48d168c5b162468c462b9ad235c2314cd691ae5189e6b48d748c4b36446cc46239b22366a310cd911b39187e12e8da88c3b09746d5461b8b0e399a30bc5871cd118567478e948c133a3c74b46078b0a3b1a301c5831db518062c08ee48bfb162468d45fb84ba36b22fcc57f1e6900b60168c968bef15f478b45ef8ad63c822f6c02d193100960128cb28bcf1bfc2f3c7010895179635d85e58d5e0bba2f1c15d0bc7059417345df817e177e049810288f311e454845dd821a08ea2edc5d70bb70f9c2e945b3951616ce59185b389f20996545826594ae16ca05dc0bb03f1097e549825f84be09961328a4c895312a454845d7912e2a2a2eac5350bab15042eaca790bab029c07e45d389462a4229cc7050d2d14ae29c852b8a562a5a2e5c0b505a517260d082e48b8f2a2c2e3c8db0b8318342e0c6110b830a1421f45bf84aa0a3a0fac16103e916f60e882ee8b6b0fc435045b39166236a2d8ca93096916b626685ad952216b61b185ad87c6128a2cdc6490b37157c36b458f828a163e05480fc886f10dc2c7c06503f1163605182d28b1717a42c5c5f105c90e36383873284c7098c1c6c7b114f90db6548836d87da128a19aca7d066b0bbc19ac3f1066b1c6c3aa43318c9a0cc632381f285b32a2416cc38105b30bf4168c2d105b30b6454a432f84a2132a193c6ab0dbd0c961f88754829f053c6084025804a00b6198802d805a0c966338c72829f053c192c027064b0dec609414f829e0c96181832596e60c961978325866a0c96092832586020c96195832581660c960138bf486070c9c181c32506070dac181cb3506072ccc181c36d06072d14181caa1168d00b6181802d805a0e361be838d98460e36610838d871a162e61d858b959e30f22c4cd0f0b131bf4686425d8b120976540825d9b42097612e8d9e8b1336842c4c51f1b3d161e72f8587861239822c2cebf0b0b001c76045839daa160e1f38ed28b033b742c0c0091dbd15fe797857f898a3cb22becf0f0afb2a442bec4611e2115ae78c856b9e3615ae2b5818b83162a4a2b5c56b152115ee0db81f883eb06fc0fa457988aa0f122bbcdcd0aef1f4c6e740139bbe004e6f080138ff2004e3f68a96801b00d4006c013001b003454a4575818e15d60658a948ae7191c34b45718c8e0f422b7c75314f915b637b850683971c340e5c1cb14f915ae78c856b88f23c6a2b4cf431e8915961788a968243113c090c1210895158605e833c8abb32742aec66f193d15663358a9687cf0f9c54845579512155e4118557964220822a8ca970aa319ac2a8c52b0d4114462888a78859f2a4c167c18b0aa10b1e16382cf954a0b3a2aac32f066915465278a928a9f37342a7c7df1b9d15360db81fc825f29ec097c0ab025f04bc2a6c0bb0219152e2db854b8b7a0b922a4ca930a93292c2a4cb1b14a1151e05b8a788a3f09c428f454588c2151622d8a208a8720ec46b42fd95120bf617b82fd95520bf229bc7970a6f06dc53e4411881e) (ReplayFast.packedGroup 6 0x157c179c2f305ef0bdc340ca790d030a94340c7530d011db6540876d828a0d2237ec9490dfb256417746bf94fa1afe33b86bf94f21afe32486bf8abe1afe14486bf8dfa1afe2cd86bf8dc21afe4a486bf85de1afe1f886bf83a61afa3b2c26315251d7e1f8874485b7383c16dc2db1c191d763ec868e8eaf165c3abc5ab05c91a063ab82d287931d141e4c699079329e41e4c40107910af66f682bd9c020af670e82bd8c460af672882bd8c7e0af631382bd9d660af631582bd9c9e0af631082bd9c2e0af670c82bd9c1e0af670682bd9bfa0af616d82bd9bce0af616982bd9bc20af615e8dde87ef0a141fb42f58fa21a02041c40116dd00ee17a803b85e600ee01d808381062a523adc2d30eb719743abc1bb04391d564f58a208ea7032c3a9c0c70ea70b4432e44219526096a20cc42108331064173475182061d4655781068e9f0c746ec474d8b161d36172874d836e1d362f5823a8e8f17d43a3c5eb05c91d1634f874596161a623a1cdcd0e870a6c6e7473f8b161cfe0e1873f83421cfe11d873f8bea0b9239ec0af14f1156633285588e73199439cc66b09c51cde29b873784e2087a14bc29708d11cd618c84e6858f0b1c543472795161c9e06e86b08e4b29ec392c55f0e4b1674306472395161c8e41986928e432a2c390c0dd0d610a4614885568e3b333c38ec5e519991c66543871986220b1238bc28707751c5607981f287e73bcc1f9c33f1de105e664f817982f2327206ec8bb07e5036606e80d981b20b4a0bfc17d02fd139618384e48e27049c173471181d20872377c6df0ddf0c9c37741179846045e08b8c208e1f092c387c2e50e1f0634387c1910c75140e2818a8887ef065c1fb470d83161afa384c06902751c0e1e7870387b20b9a379c2a708d11bc600a8a948ddf1acc17746c79be21b1e6f686c78c721b1e70286c79c021b1e70d86c79c2e1b1e31186458c42191672886179c9e185e31f86178c56185e75986268b631e5c2d8413982720b9a02bc05714f117ee23e84a8894f0d6425345ef86c62a422e3c4cf06370c6c54345bf9ba6378a189cdd31bd1049609283128b13185c18945879a7617ea1bccd3b06f10dbe1b78d228afb32e4669456b997233622aacc8d19450cae6468ca886030c041954125824a0dc62f783718b120dc62c3837186e212662be84998ad60e661cc85548743144c2e3439989320e661d0839986520e62181c5bf150102ce18180b286f70c0c1bd414f8606053a320c3030c81049618181248bdf0c0c2f74589860616222c3c3030b0d0dc618183708afb0c0c2be456b860615aa2aac3030aa91266181849887430c0c1d0439986060e62243c303090d124e181849286530c0c1944643919e2332302c8cf0c0912364b986c6886326e43f2432d940227fa13ac2750919060e2188182829f053c1964641829e30aa1bdc37b0c81121e2438c268927124c61340b38166309a320c0b318590ca605983288bf317e479f462d8bf23cf2190cef9064111c62388eee8c4f189c77743af875e18b231fc3af1d4d000671080008c4b388431246399c3e189231bcdf51c1118d66f98e088c2b37d4705400b801637721d4c6150751187e30a861e8c13182430f46339a6a352a318cd331a9518be69a8d4c8b0b34cc6a6433b99c60cea24bcce30b0900960128cca873b0094664437d86fa0e72196c32d092d121e2438c0c816702cc60644938166124a314cf411e890dae5a3836a89032d1c240442988523bb21d6c3ad0c5118b61d68ea88c570eb475143ab87563a7a314c3ab1d4902ce0598bf4829f02cc0a744878166121a2fccf2b0bf115fe794857e86433c0c19043239e020c8a238ceb708e1189e75a8470875f39541d740019c6e0002312ce3500010ed671983b48c4738c41da43b39c5e0eca310ce2d07650ec671483b0801736f4005431f9b760c7a18ecdb906390c566db8314862736cc18943a99b1e0ea230fcd8d07510e9e6c583a68c3b36241d3439f9b0e0e7a30dcd85073d0e3e6c1838e84bb36041c74125824a097230bcd7d04b904960928d7e8c2b359c31346099aca189a303cd630c51180e6b086288c03357c31545fd9aba18aa2fdcd5b0c7d17de6ac863e8bdf17bc32043799aaa1902092c12506f117be6ab8125824a34e22c4cd3d024b04946904587824a349219dccf90675161667d833a86ef33dc1bb458399ea0dda1baccf306e91606678837486e733b41b943718b020dc21b7cce906e10496092836e8b0333ac092c12519a115f666a8125824a32da2b5ccbb024b04946504555994a04960928c8a8933049464743a598e20e921d1cc6f07450e8624c83a0865731ac1d04125824a0caa24cc12518d90e76625839c892f31241ce439b988a0e6a1ccc49707310c066208398824b0c04092449798860c061808c2486530c04614414f8652053a1bdc37b029d0c061808c0a8927303c180c30117e5121e1808bf686070c0c2aa43b79e920eda242cf4b076d0dae599836a89032cd41b54321864217ba191c3230ad50c8619085f686470c8c2be447188e21802214c4290b0111c62388602885310a42c1447188e2124a214c429090911c675e860688533aec2c243af875e18221d6c3ad0c290eae1d58630875f0ebc23843ad875a12021d5c3ab08510ebe1d78e80875b0eb473f43ab875639f21d7c3af092d))) (q (q (ReplayFast.packedGroup 6 0x1eae32087ab97e21eae61087ab823e09d2245c34b0609003e007848b9502122e0d6848b9502122e0a2828886a32a041a8c1ad05110bd60b181f285c32a24170c56305e9060e6e681838fb2373a0c0c351030306040c1c18309150b5670782d59c1a0b5617082d585aa2a5202fc05f0f551f4632e87cd88fa08723e1c9150f87247c17744f1993e13c61a28c9c801f2a04007c145001f2a44007c0a9001f003c278c7c309e3191c278c7c909e3286c278ca1f09e32644278c28d09e30954278c7a709e329f4278c7c109e30fc4278ca8709e31a84278c36109e11f2654087c9836a0a223e3c72f14351f161f88a7c8f87003c3e1c0a90f872a043e1c1450f872a443e1c6470f8725243e1c9590f870a343e1c2890f8706d43e1c2130f870d843e1ca870f871f043e1ca7d04a91f0623c87c187e213f658986a084272564109c9490427191c109c103042703f4109c401042713f4109c3e704271294109c2130f8316d453e44fd8c8e1a5a007ca81001f0514007c00f05190ef61f3869684eb171419c400f9502003e548800f8f82003e0078275828a09d6054827588c209d60f9827583f209d60da827584ea0ef61b083bd950e0ef61af83bd86ce0ef61ac83bd8c9a0ef627e83bd877a1f0e3c087c3821a1f0e0e081708f1b043409843bd81520ef623083bd83e60ef632683bd83f20ef60a283bd92920ef612d83bd821a0ef60e083bd95260ef609883bd8f520ef609b83bd80fe0ef603e83bd8dc20ef653c83bd8f5e0ef634b83bd8cd20ef60ea83bd8a2e0ef61de878d845a1e3227eca8b09fb2a2427ec8350d2509d60f982758c9a09d60a2827581fa09d62e98275880209d61f38696801f003c50d419d87861792007ca81001f1f04007ca91001f2574007ca89001f254c007407b82960b9a03bc0ab00ef2b3c09b400f9442003e545800f9292003e4ac800f84aa003e53e800f87e2003e0d9800f80e6003e0da800f8152003e0a2800f801e01de1ac807786c201de1b3807786be01de543807780ee01ee0fc807b8f0601ee03d819d9526096a03dc0a900f727a403dc10d00f7070403dc13100f71ea403dc13700f701fc03dc07d00f729e403dc7af00f501de1b08077950e01de1af807786ce01de1ac8077929201de4ac807784aa01de53e807787e201de1ff807788ba01de24d807780ee0676549825a82df04d40b7c0ab02df012c3d440d59526035620080d58a6a035608380d58066035653c80d5808a035603780d580fa03563d480d585a6035622a80d5826e035606f84fc80ef02a403bc14500ef27a403bc9eb00ef096403bc10d00ef04c403bc07701ab070406ac7a901ab04dc06ac07f01ab01f406aca7901ab192406ac7af00f71a7403dc66900f701ec3584077826201de0fe8077846e01de326807780c601de03b80d58d3a035633480d58d5e035637080d580fe035630580d5826e035634980d58d6203563d480d59006035645d80d58006035632c82e480ef04c403bc40100ef14d403bc10700ef29e403bc07d00ef04dc03bc7a900ef000c03bc04300ef030403bc03500ef0ba403bc2ab00ef114c03bc41900ef2a5403bc19d00ef1b8403bc60b00ef1964390400f9292003e4ac800f84aa003e53e800f87e2003e0da800f8152003e0a2800f81fa003e200800f801e01de2e980778f0601de1f3869c801f2564007c949001f0ffc007c073001f06d4007c00f00ef2a4c12d400f88ba003e22f800f828a003e054800f8206003e07e800f801e01de200807780b601de12a807794fa01de1f8807784c601de4f4807793d601de12d807782de01de0228077838601de1138077837e01de06a80778d3a01de1f38077894a01de2ef80778f5201de09b807780ee09d618682758832114a06aca7d01ab0f1c06ac64901ab26ac06aca7901ab1b0c06ac07d01ab03540b8c7a9026d05be07e816f880205be53e816f87e205be0fe816f8c9a05be34e816f87ce05be252816f8bbe05be086816f846e05be098816f82de05c60148171868605c609b81718cd205c63d481718d5e05c600181718dc205c627c81718c1605c634981718e4205c6401865882df018c0b7c64d02df29e40b7c16f02e3157c0b8c17104eb1b8413ac2750f8717943e1c30f06a104c609a8131956a04c23e0ca810f83051414447bf8d421efe34b87bf923e0fc23ddc2d30f7307040fc47b786c22a1a3d7c5350f5f10043d7ca870f570d8407e47a987021ea61c382d28f4f279c21047a58cba041a3d0ce0f0f430b7c706474f97de1d3e2e28bf08907197424145eb8bea17aa280c61b0e9d01ee53c807b917601ee3ab807b877a01ee280807b80f6037217aca8905eb20d417a479f8376148a3ccc3450f3300240bf47919a7e1e466eb87918bee1e4612e83148107020c5b646458626191670186459c3a191631186458b7e19166ff86459c3219123a9ca810ea706b414745eb8a2a17ae2f5875386160b920b3c1670ea7058c3a9c7530dad1e362cb872088672574219c96108672a24219c31908651e2e2e682e487d30fa4256407b8fae196203bc07700f701ec54a47859d321e164638e9a8f0719243c1c73d06611e0603f86d68eff254c3bfc64f15151df60c286dc8ee70354169477194f61dc60568771815e1dc630687538abe29e2340c0dd08350bde28a823a85e72a24179c07f05e7) (ReplayFast.packedGroup 6 0x1e2808007800e14664c885199a6e14660fa851983f2146679285199a8614661f98519844a146631685198bfa14661908519999a146630d851999ae146618e851986e614666ec85199a4e14663c880708a031e0c280c7c90a030fc434f43e195160f8641d83e18d1219ba168cce505a332d4168c00f05a330ec168c08305a3053c168cc6505a30e94168c5ed05a30e74168c94905a32564168c4f105a332bc168ccc505a30cec168ca9105a32a04168c95d05a33894168ca8905a3008c168ca7b05a30134168c7c905a30954168ca7d05a3353c168c0cd05a30e6c168c3a305a33254168ccab05a33304168cce105a3160c168c2d10f81030616a80c181820f86024810685a3254c168c05b05a32524168c95905a313c4168c96105a33b9c168cefd05a32a2c168c78505a30d9c168ce7905a30d84168cdf705a33aac168c35f05a30d64168ccb505a336bc168c64705a31934168c6cf05a31e0c168c64905a334dc168cc8705a3333c168c46105a329e4168c63305a33244168ccdb05a31d54168cf2505a31fa4168c0af05a3329c168c58105a335e4168c1fd05a332f4168cd3105a30704168c60905a3351c168c2d305a3002c168c60305a30b6c16843439b5e0d0e54083439af20d0e12d834381c20d0e30e83438c520d0e6958343863e0d0e31683439a860d0e6ed834386420d0e2fe83438c6e0d0e280821285a31214168cdaf05a32a04168cf3705a31184168c45d05a31d54168cd7905a3096c168c0e105a31874168c62905a334ac168c31f05a318b4168cd4305a3376c168c5fd05a318dc168c61b05a30c74168cdd905a3084c168c32105a33bcc168c4e51de1084e6f882139c0a084e70d82138c46084e31282139ca2084e31f82138d8e084e31382139bae084e7598213862a084e315821384ba084e72782138bee084e31082139a7e084e70b82139a4e084e700821386e6084e6f5821399ae084e6f082139bbe084e3fb871c81830b6c060c2d501830304169419792b2065e37e819787c2065e3528a9680470134011ca9100471f24011c023032f286c0cbc461032f01d40cb41d38c8e1f020cbc73d032f1e0c34b407587ce174a011c04d00472a44011ca8100472574011c00f0047065c011ca7900471424011c7c900470a24011c94900472564011c1ab004706cc011c9610047098c011c73d004702bc011c0fd00470954011ca7d00470fc4011c0230d4101c654580719d561eaa02dce4900b70f74723402394fa008e0248023815e008e02d80239512008e32380238c9a008e1e380238f06008e0fe8023861e008e4d5802388ba008e2a2802393d2008e0df80238386008e1128023844e008e17380238d86008e2e280238672008e16880238806008e21e80238832008e54a802380ea008e038802380460be20cbc949032f1f240cbca7b032f19240cbc55f032f1b840cbc535032f2a040cbc263032f29ec0cbc697032f0f9c0cbc669032f09540cbc1d1032f074c0cbc1d5032f1b940cbc4a5032f29f40cbc545032f062c0cbc9e9032f1b0c0cbc213032f146c0cbc519032f183c0cbc7d7032f14240cbc1970f15084e05682138b2e084e2d582138f16040a026c04d04272a4c109ca8104270a3412d404d95220136543804d86c201363e4804d801e013653d804d809a084e2cd82138cee29e2039ca8700e70f8c1a1404d951601363c2804d9d560136548804d950e01361b0804d9cee01366fc804d950201363e4804d801e013653d804d99ca013665a804d98760136041804d829e0136632804d874a01362f6804d873a0136242804d9b5e013679b804d92ba01364a9804d929201364b0804d92b20136544804d9c4a013677e804d851a0136144804d89e20136773804d8e8601361f1804d86220136039804d84c601360d9804d995e01361a1804d9c8e0136229804d998a013653c804d89e6013619d804d8c920136314804d99120136649804d99560136660804d99c201362c1804d8ebe013612a804d94fa01366a7804d819a01361cd804d87460136648804d994e013665e804d99ba01362c0804d9a620136792804d894a0136372804d8c5a01360c5804d88c2013622f804d88ba01363aa804d9af2013612c804d81c20136695804d89ca0136779804d8642013635f804d85de013615b804d9bc2013602682138c5e084e30482139a92084e00582138c06084e31a82138c3a084e31c8213863e084e6ed82139bde084e70282139c36084e31182139ca2084e31f82138c4e084e75982138c56084e72782138c42084e70b82139c02084e6f582139bb2084e18e82138c36084e2fe82139a86084e69b821383e2084a026c2d5009b0134342c0c10d091afe15686be89cb139419f475f84aa1d7e3af8a7c8fdb26443e047db8fb62a2a3f5cde10fd72bb46ef47e99b9a1fa61558dce8fcf162c307473d88021cf629a873d8e7a03f23f2ca810fcb098414645f584aa0a32066c641019b308c066cc21019b17d406645f3984617ce2f98c20837b34740dec1bd1a3d1f8e1f385d28fc33a643f0ce9b0fbf0e543efc39305a50ef60f983bd8dca0ef632683bc8f571e1436340d397de034e0698bf0819b3024066c37b019b1eac5f7404d85b6013616a804d85a6013602680cd819a03fa3eece0f0fbb2bcc70647db918a1ae23e9c0dd0d711eae60487ab86f6)) (q (ReplayFast.packedGroup 6 0x19041a1c185068706341a1c00b068717f41a1c39b06872fc41a1c48106870e9c1a1c3a306870dc41a1c12506870c7c1a1cc910687376c1a1cca7068732f41a1ccd706870dcc1a1cd27068734fc1a1c5f706870e7c1a1c38f06870c741a1c315068737641a1cdd7068737c41a1cded068718541a1ce07068718941a1c263068728c41a1ca33068728d41a1cef3068718a41a1c62d06870c841a1c6450687122c00942638a8a098e0db81f8840b2a04102c27b040b2a2c102ceab040b051c102c141040b0814131cb2304c71ac4131c26306872a4c12d426392a6098e4b082639502098e267826387c6098e6fb826387ba098e22782638102098e1ec82639646098e73c8263907a098e418826392b2098e4a48263996a098e3c282639166098e46282639176098e27282639de6098e28c826384c60d0e0e9834394fa0952131c50104c729e4131c95904c72a04131c3e704c72524131c26306871e0c1a1c255068729f41a1c3f10d3d098e69b826392ba098e54482638fd2098e4ac82639502098e4a9826392c2098e1ee8263889e098e1ec826389ca098e131834387c60d0e6fb834381020d0e1f38343996a0d0e61d834381060d0e0a7834398ce0d0e1d283438bda0d0e4a4834389e20d0e6578343998a0d0e53d8343873a0d0e24283439b5e0d0e23083438a8a0d0e12a83438eaa0d0e51583439e4a0d0e53e83439a9e0d0e6bc8343819a0d0e1f8834381c20d0e1cd834387460d0e64a834399560d0e660834399c20d0e24b83438c620d0e304834380160d0e67283438b060d0e69783439a8e0d0e30183438686159636885658daa159618285658d2e159629684d6868733941a1c949068725641a1c3f106873bcc1a1c9530687016c1a1c96106873b9c1a1c4f106873bf41a1c95d068738941a1ca89068732d41a1cf37068718441a1c51b068719341a1c6cf0687321c1a1cccf06870c141a1cc910687336c1a1c15b0687329c1a1c581068732f41a1451b9292146e4ac851b87e2146e34b851b8dc2146e296851b8ff6146e35681968a33257428cca890a3329ec28cc5010a3329e428cc7e90a3339e428ccc3b0a33020c28cc14f0a33319c28cc3a50a3317b428cc9590a33252428cc4f10a3332bc28cccc50a33254c28cc05b0a33258428ccee70a333bf428cce250a330e7428cc4850a3336bc28cca810a333cdc28cc6cb0a331bd428ccb170a331b4c28ccce50a33333c28ccc890a33183428cc6110a3311ac28cc33b0a33337c28ccc930a3310fc28cc2550a331d5428cc5830a3332ac28ccd370a3329f428ccd4f0a3335e428cccc10a3318cc28cc0cd0a33038428cccdb0a33182428cc39b0a3334bc28cc5810a33002c28cc3a30a33351c28ccc910a33180c28ccca70a3332f428cc15b0a330d0c792415b9c1e056e16a815b82b61592102c2050a332a4c12d420594f60816349820586ce081635c82058ee208164ac820592920816294820584c608163ed82058b6608160c482058da2081636a82058da6081628c8205840a146e0e9851b84aa29f2102c4a9040b062c102c1f9040b081428dca7d0a370fc428dc3bd0a371c7c28dc4010a371b0c28dc5c50201146613185198a8a146612a851994561466518851994fa14661f88519860a146626b85198a5a14662e185198d3a146636185198e3619a20c4c60d03130624308450194f614062af8501825614063068501850a1d5a1eac60d07ab18441eac18907ab0a1427c4259801e09665408259800e0966548825984b20f52256c59b14f50f8653d83e18abe0f862d4860c87ab2a1c168ca1b05a31184168c36105a30f8c372413d827a1c4a12cca7b04b32a1c12cc36104b3257412cc95304b3258412cca8904b30f8c12cc07304b30c4412cca7904b3112c12cc45304b3192412cc55f04b304ac12cc1b504b309ec12cc6e104b3183412cc5ab04b30964168ca9305a31b94168c45f05a31174168c54505a31154168c77505a317ac168c1990471096637282598b560966230825988be096622e82598eaa09662f58259894a096611c8259824e09660cc8259833e0b9a060ca7d01830e54060c3930eb501361ea804d88e61292011c3e30959001e5408007851a001e00380239526096a003c04d000f2a44003ca81000f003c003ca7b000f3394003ccb5000f30ec003c083000f053c003cc65000f0e94003c5ed000f0e74003c023000f0d64003c361000f0d9c003c35f000f37dc003c2d1000f0954003ca7d000f1574003c0cd000f32bc003c39b000f3314003c3a3000f0cec003cc95000f32ac003ccc1000f3384003c583000f2a04003c255000f29f4003c55d000f0d04003c259000f1f24003c289000f06ac003c1b3000f353c003ca1f000f279c003ca1b000f1184003cd79000f166c003ca79000f3394003ccb5000f36bc003c0af000f0384003c783000f34bc003cc89000f1354003c62f000f3244003ca89000f3894003c609000f329c003c7e9000f0304003ccbd000f002c003ccdd000f1604003cd2b000f3524003c603000f001c1f0cb1307c324942da40079b5e001e1a080079af2001e30e8007863e001e6ed80078c6e001e07080079a56001e0578007890a001e540800784b6001e31480078f92001e02d8007943e001e4f380079436001e23080079dd2001e73c80079e6e001e1f080079dfa) (ReplayFast.packedGroup 6 0x25640c2c1d3030b0fc40c2ca8b030b23140c2c953030b016c0c2c961030b3b9c0c2cefd030b25740c2ce25030b2a240c2c485030b3cdc0c2c18503d728c40f5ca3503d73bcc0f5c1eb049718a4125c321049718b47924185917606164598185944206162a2818584960616387818583f2061606e81858dfa061638f8185830a0d0e4d586c285e327ac178c7a305e31514178c78705e3070c0fc411d95020476545811d92a60476274811d851e04760da811d9062047641e811d96460476358811d8ee20476459811d918a047645d811d837a0476131811d9a9e04764a4811d92b204760e9811d9a6e047665a811d98760476041811d829e0476633811d874a04762f6811d89e20476657811d998a04761ce811d99ca047619d811d992a0476655811d99820476670811d8b060476319811d92ba0476544811d8a02047653c811d8fd204763c2811d9cf204761ee811d92c20476755811d9b5e0476308811d83120476235811d8e420476510811d8eaa0476184811d94560476518811d9466047651a811d9af20476070811d8c120476697811d801604766a3811d8c06047630e811d863e04766ed811d86860476367811d8a3604761f3811d8cd2047648d811d88a60476183811d8d5e04760cb811d84720476178811d823a0d2e28a834b952a0d2e1ac834b88320d2e22e85d2868703841a1c485068718a41a1cef3068734dc1a1c949068725641a1c3f1068733941a1c9530687016c1a1c96106873b9c1a1c4f106873bf41a1c95d068738941a1ca8906873cdc1a1cccf06871b841a1c3050687336c1a1c64d06870f1c1a1c15b068716041a1cc870687246c1a1c6ad068734ac1a1cc9106871ff41a1cd430687329c1a1cf25068737dc1a1c5fd068732f41a1c62d068718dc1a1c61b06870c841a1c31d0687376410942639292098e4ac826383a6098e1f8826394f6098e280826394f2098e4a9826387ba098e4b082638686098e36882638daa098e131834b8a8a0d2e0fc81b6868725241a1c9590687074c1a1c46b068728841a1c755068728ac1a1ca31068706dc1a1c42d068708f41a1c64d06871b841a1c51b06871abc33441bd94f606f654581bd964606f635881bd917606f646281bd916606f63b881bd906206f654081bd851e06f60da81bd92a606f627481bd92c206f653e81bd837a0d0e36883438daa0d0e101834386860d2e21f834b8c260d2e3a6834b93260d2e32c834b90060d2e402869c868729ec1a1ca8b06872c8c1a1c6b1068722ec1a1c501068729e41a1c8c5068720c41a1c3dd0687098c1a1c545068707e40db42639462098e4f582639466098e1828263836e098e216826389ae098e11e82638476098e0b5826382c2098e17882638a5a098e01c8263952a098e34e82638832098e1f3845284072564101c94904070d2c101c4d704071984101c6710df907ae54581eb964607ae73c81eb906207ae18281eb89ae07ae17881eb8a5a07ae16a81eb8d3a07ae03881eb901237da0deca7d037b29ec0dec611037b11ac0dec74d037b1d540dec309037b06dc0dec23b037b047c0dec7d10a29066e007819b9502066e003819b9516066e12c819b8d26066e35c819b87aa066e548819b86ce066e289819b840a066e147819b836a066e0de819b9526066e131819b84ca066e0c5819b88ee066e0cd81eb89f207ae13c81eb916e07ae2a281eb89ee07ae21c85d2833725240cdc95903370fc40cdc6d503371b440cdc88b033729ec0cdc2030337184c0cdc1a503371cfc0cdc3f70337066c0f5c6c303d718ec0f542039292080e4ac820387e2080e36a82038da2080e0c28203831a080e0c882038d86080e31d8203835e07ae33481eb8dfa07ae34b81eb8a5a07ae3ff81eb8d5a07ae10181eb83d6135a132c3c504cb10e425242639526098e53e82638cae098e27d826388ee098e22f80c0837b003c0deca7b037b2a040dec007037b2a2c0dec771037b2a440dec693037b0d9c0dece77037b1ae40dec513037b14040dec259037b222c0dec205037b0a3c0dec1b5037b25640dec949037b3aac0decc67037b020c0decc09037b14a40dec7db037b09940dec5b3037b06240dec1bd04c7074c131c43f04c729f4131c74d0c2506f636a81bd991206f653d81bd8ab606f62a981bd8da206f64ae81bd951206f653c81bd8fd206f679281bd911606f654081bd851e06f60da81bd92a606f667281bd80b606f64b081bd9dce06f677e81bd9c4a06f64ac81bd929206f665a81bd837a098e1f8826384c60d0e24583438c260d0e39f834387ee0d0e0cd834289172524245c95909170fc4245c18509170634245c191068718ec1a1c66906871bf41a1c697068726ac1a1c7ff06871b0c1a1ca3f0d59098e36a82638da2098e4a4826394f6098e3a682638c26098e1318343831a0d0e0c8834394560d0e518834394660d0e31d8343860a0d0e33483438dfa0d0e26b83438fea1ab20decc3b037b053c0dec3a5037b17b40dec4f1037b32bc0deccc5037b333c0deccdf037b160c0decc93037b32ac0deccc1037b336c0dec581037b34c40decd37037b351c0dec39d037b0cec0dec62f037b1e140deca81037b0a3c0dec1b5037b29ec0dec485037b36bc0decf37037b29f40decd51037b06f41a1c74d0687180c1a1cd2b0687308c1a1c61306870ea41a1cd430687)))) (q (q (q (ReplayFast.packedGroup 6 0x2524009c4f1002732bc009ccc500270e74009ca910027254c009c20500273394009c33b00270a3c009c1b5002713a4009c05b00272584009cee700273bf4009c95d00273894009ca8900273aac009c14700270504009c485002736bc009cf3700271e14009c8b300272314009c8bb00271404009ca7900271fa4009c1bd00270334009c3f10027074c009c39b002734dc009c3a300273254009ccab00273304009cce10027160c009c6330027098c009cd4f00270474009c6d10027154c009c6d50027333c009cc890027336c009cc9100271604009cca7002734c4009ccbd0027351c009ccd70027180c009c37300270ea4009cd2d0027002c009cd43002717f4009c3a700270c7c009cddb00270614009c22f00272914009c7a3002728fc009c7ad002718a4009cd7900273bcc009c4d70027056c009c01304970384125c61b049714b4125cdef04970c74125c69d04971854125cdd9049508be548822f950208be007822f800e08be0a0822f828e08be12c822f840a08be0cd822f94f608be545822f964608be358822f8ee208be4ae822f951208be45d822f8a0208be53c822f8fd208be0de822f92a608be274822f851e08be0da822f906208be41e822f916608be462822f84c608be633822f987608be041822f819a08be1cd822f874608be08e822f99ca08be368822f999e08be65a822f92b208be4a4822f89e208be36a822f991208be648822f994e08be65e822f99ae08be1b9822f9b5e08be0e9822f9a6e08be0a7822f874a08be2f6822f995e08be662822f992a08be655822f998208be670822f8b0608be66d822f8b0208be698822f9a8e08be1ce822f867608be319822f9a9e08be301822f875208be005822f9a5a08be6a1822f8bfa08be1d3822f863e08be6ed822f830a08be2a9822f87e208be3c2822f9cf208be02d822f92c208be773822f9dfa08be712822f9d5608be242822f9e6e08be11782f194620bc64f582f1946a0bc677982f1860a0bc66bc82f18c520bc626b82f182b60bc600982f181c20bc630d82f18a5a0bc66f782f1863a0bc634e82f18c2a0bc66ec824b9012092e792824b9bee092e316824b84260c82117c95d045f2a24117c00f045f2a04117c007045f29ec117ca8b045f0964117c19b045f2c8c117c6b1045f22ec117c501045f29e4117c7e9045f36bc117ca91045f0504117c147045f0814117c953045f13a4117c28f045f06d4117c831045f20f4117c771045f22cc117c8c5045f06f4117c263045f353c117c949045f2564117c1d3045f34dc117cce5045f32d4117cc3b045f020c117c14f045f319c117c3a5045f17b4117c4f1045f32bc117ccc5045f0334117c39b045f0e8c117cc95045f32ac117ccc1045f3384117c583045f0474117c6d1045f333c117ccdb045f1604117cd31045f351c117c603045f1b54117cc89045f3244117cca7045f32f4117ccd7045f0dcc117cd2d045f350c117c5fd045f0e9c117c31f045f376c117c39d045f0cec117c633045f0ea4117c00b045f0fc4117c785045f39e4117c3dd045f016c117c961045f3b9c117cefd045f3894117ceab045f1214117cf37045f1514117c1f3045f05ac117c161045f0fcc117c22f049735e4125c0e10497186c125cd2704973c94125c31d049734fc125cdd9049717dc125cdf104970974125c61504970c54125cdd7049737b4125ce0704971894125c2f1049714b4125c80b04971fec125c4d7049737dc125cde104970c14125ce010497379c125ca4104973874125cdfd049718a4125c62304973864125c62d04973944125c6210497185c190422f801e08be540822f800e08be53d822f951608be12c822f833608be591822f8d6208be45d822f8a0208be53c822f952208be102822f851e08be0da822f929208be4ac822f828208be0a3822f837a08be0e9822f8ee208be2a2822f83e608be0b0822f82d608be0fc822f92ba08be544822f8fd208be4a9822f89d208be418822f907a08be459822f918a08be131822f98ce08be61d822f810608be066822f873608be1d1822f823a08be672822f8da208be667822f996a08be278822f8daa08be644822f992208be653822f997a08be66b822f86e608be6d7822f9a6e08be0a7822f874a08be2f6822f995e08be662822f992a08be655822f998208be670822f8b0608be66d822f8b0208be698822f9a8e08be1ce822f867608be319822f9a9e08be301822f875208be005822f9a5a08be6a1822f8bfa08be1d3822f863e08be6ed822f830a08be1f8822f87ba08be4b0822f8b1608be345822f861208be117824b8382092e12582f18d3a0bc61f382f188a60bc625582f189ca0bc622a82ce849717a4125c401049714b4125c4e304970c14125ca3704971394125c6c30497114c125c3cf04970b9c125c40304970b5c125c2d304970ce40f5c3590201061636a81858da206166a78185950206161478185836a06164a4818592b206160e981859a6e06161f881859516061645d8185918a0616459818590620616274818594f606166d781858c26061617881859af2061607081858c3606166938185863a061669f81859bb206162fb81859be2061612e81858c2a061618a81859bae06160c281eb946607ae3d681eb944207ae26b81eb8e1e07ae29681eb8cd21a720c2c6d5030b1b440c2c949030b) (ReplayFast.packedGroup 6 0x3c003c0070027004c00fca1b003f118400fc771003f007c038c08b00e301c4040c501010329e4040c2f501032a04040c11d077101c60458071951601c65408071917601c6549807184b60ee200fca1b003f118400fca87003f0d841b64013800e004e00780139502004e5488013835a004e4ae801392a6004e4b080139512004e14780139516004e1f4801387ca004e543801388a2004e0458013899e004e04080138d26004e289801386ce004e1ea80138a02004e252801389d6004e093801384aa004e54980138a52004e462801394f2004e028801392ba004e544801394f6004e3b8801382c6004e08080138066004e1018013832a004e00f8013817e004e0358180800f2a44003c00f000f32d4003c00700270964009c01300e301c4041ca7b01072a04041ca8b0107286c041c4610107287c041c08b01071dc4041c7830107020c0c2ca93030b0a3c0c2c1b5030b12b40c2ca79030b1b5c0c2c6df030b154c0c2c55b030b0b240c2c657030b29f40c2c7ed030b07cc0c2c1f5030b05ac0c2c455030b13dc0c2c8c3030b23240c2c5590181020e65a8083801e020e5408083800e020e548808384b2020e009808394f6020e54580839436020e23080838f06020e3b8808380e2020e0458083943e020e13c80838a52020e46280839176020e23580838aa6020e2ad8083851e020e0da80838106061653e81858ab20302041c1b70107020c0c2c99303f1020e53d8083836e020e3a6808383f2020e398861280e32a04038ca7b00e3022c038ca1b00e31184038cc3b00e3020c038c14f00e3319c038c3a500e317b4038c39d00e30954038c11d00e329f4038cd3700e31574038c0cd00e31e0c038ccaf00e30e6c038cc8900e33314038c3a300e3324c038cc9100e332ac038cca700e33304038ccbd00e33384038ccdd00e3125c038c37700e318cc038c071030b2a4c12d4071950201c653d8071951601c60458071823a01c650d807188c201c63b8807183f201c60f9807180ca01c669b807184aa01c66a7807194fa01c650f807184f201c677480719d5601c60a38071828201c624280719b5e01c679b80718a5201c63c28071868201c64628071917601c65158071946201c65198071946a01c66bc80718a0201c623580719de601c631480719e4a01c6070807184ae01c61128071838601c60e080718c1201c653c80718aa601c62b380718ab601c631680719a5e01c6666807182d601c62ac8071951201c671280719a8e01c666b807199ca01c636180718fd201c6301807186ea01c61b98071801601c630e80719a5601c66938071863e01c66a180719a7e01c66ed80718bfa01c62fb80718c3601c612e8071863a01c618a80719bb201c66eb80719be201c66f680718c2a01c670380718c4a01c60c280719cf201c63498071907601c641f80719dfa01c616880719c8e01c619080719bee01c6038819b9c1e066e706819b85b6066e16a819b85be066e13a819b8092066e173819b8202066e1af82bc830b2a2c0c2c88b030b16cc0c2c3f70ef9047650f811d943604764c9811d9322047612a811d8f4e047653e811d87e2047608e81859526096a08ec279023b28ac08eca3307f1022e545808b8d72022e59186b080272a04009c0070027003c009ca7b00272a2c009c2590027066c009cb2300271ac4009c95300270f74009ca9100270814009c28f002706d4009c4e900272574009c95900272584009c9490027051c009c14100271dc4009c01301170474045c07f0117157c045c6d50117022c0c2c1d3030b29e40c2ca93030b2a240c2c197030b06140eac1f303ab07e40eac16b03ab07040eac45503ab0f140eac4f703ab114c0eac47303ab11d40eac39303ab0e5c0eac3e703ab12540eac2e703ab0b4c0eac69703ab0a940eac40103ab0be40eac03503ab04040eac2dd0de10616549818588ba061622a8184832f06fc0cb41bd952606f623b81bd878a06f632b81bd88ba06f60ad81bd88aa065e0b081fc818313f434f408b9526022e53e808b89f6022e23b808b872a022e1c9808b878a022e060808b85e6022e21c808b8116065e22f84ae823b004c08eca93023b003c08eca81023b001c08eca8b023b1dc408ec259023b066c08ecb23023b1ac408ec83d023b20c408ec953023b0f7408ec959023b252408eca91023b081408ec28f023b06d408ec95d023b2a2408ec961023b184408ec189023b0a1408ec1a5023b04740cbc3f1032f06f40cbc6cf032f08bc0cbc277032f22fc0cbc26b032f09b40cbc4f7032f10ac0cbc51b032f19a40cbcb13032f246c0cbc1d5032f149c0cb422f8c2208be0ac822f834a08be142822f831208be549822f85ca08be235822f861208be510822f8eea08be1b4822f940a08be302822f8c8608be2ff822f919608be1ca8514837b074c0dec3f1037b2a4c0dec6e1037b19340dec3c7037b1e0c0dec649037b07f40dec91b037b11740dec185037b11540dec06f037b00cc0dec4010d3106161e28185891e114a0adca9302b711dc0adc1b90af10476549811d94fa047627d811d88ee047645f811d866e0302009c00f002729ec009ca810027001c009ca8b00271dc4009c2590027066c009cb2300271ac4009ce79002720f4009c831002732d4009cc3b0027020c009c14f0027319c009c3a5002717b4009c9590027)) (q (ReplayFast.packedGroup 6 0x144201dc0cb0077031c01dc65d0077023c01d400f92a6003a09ccaf1095503660dd829c80632fbc018c0d917e1003e126800f83aa003e018800f87fe003e4ac800f9292003e0078139835a04e60da8139952204e6165813984ae04e653e813987e204e64ae813884af0a6412bc03104af2a4412bc1d504af06d412bc24d04af06b412bc2cb04af003c12bc3d104af1b9412bc4ab04af024c12bc3ff04af256412bc94904af257412bca8904af04e412bc68304af0ae412bc3f104af0d1412bc25504af0bbc12bc1d104af1b8412bc25704d70a5c545425780fe095e12b826b84d60a8630582a18bc20a860db82a195920882135c24d04d702a40554257870e095e3d48257855a095a09cca8902730f4409cc13904d70304135c6a104d72a1c135c53104d709ac53c4299849a0a660ea8299835a0a66018829985960a664ac829992920a660da82998d3e0a663e2829980620a661ff829983aa0a660da829995220a661268299835a0a661658299801e0a661e882998d2e0a6629e8299950e0a66298829994f20a66150829989560a6623d829992ba0a66544829980fa0a6614c82d586220b5616a834785f20d1e229834782c2052216cc16103fd0b2e32482cb8a8e0cc2157cdcd055f0a8c6e742a18542098e0b584688063003c018c1d5006306b4018c1b500630934018ca910063116c018c46100631174018ca2100632584018c94900632564018c95d00632a24018c263006329f4018c3f100630abc018c13900630f9c018c64d00631924018c63d00630f1c018ca79006319a4018c30f006302dc018c07d00632a1c018c3e900630c44018c2990063114c018c03105970be4165c06f02930524173426388ba098e0d68263836a098e126826384aa098e16c826381aa098e0ee82638272098e324826282732a2409cc3d10273030409cc6a102732a1c09cc53f027314c409cc311027329e409cc453027301f409cc29902730be409cc2d502730b2c09cc1490273058409c41dd87e207721a1ca87068714fc1a1c53106871c641a1c29914f10abe34f82af8d320abe3a282af8c9a0aba16cc4c505b3117c16cc24d05b3095416cc47d05b311dc16cc0d505b32a4c16cc9eb0bb90abe53c82af80fa0b52156c3810cb9098e2a383e883bb1e6410f40d583c20ab2007c395001f003c06aca9101ab075406ac24d01ab256406ac94901ab06b406ac78301ab06d406ac0d503bb29f40eec3f103bb1a7c0eec0c103bb0f9c1a141b386c21b9206aca9101ab075406ac24d01ab104c06ac95d01ab256406ac94901ab06b406ac78301ab02a406ac1b501ab06ac06ac1b301ab077406ac6fd01ab0d2c06a41dd952207761a381dd849a07763c181dd8152077612a81dd81aa07761f381dd8dca07761b081dd86be077654381dd8182077632f81dd8cc607760e881dd8dc2077603f81dd83ba098e1c082638f52098e32e8257837608820eec1370219035634b80d5880203563d780d581fa035608380d594f203561b380d586be035606580d5818e035612b80d585b2035618c8692801f0e54007c0a9001f0754007c1ad001f06d4007c263001f2a44007c949001f2564007c6fd001f1514007c00f01ab246c06ac2b901ab01cc06aca7901ab1ebc06ac6490d41003e22d800f849a003e262800f801e035613e80d588ba035622f80d5815203560d680d5836a035615780d583ba035615680d594fa03561f880d58792035634c80d586c2035624880d586b203563e580d5950e03563cb80d4855f06b4157c1b5055f0fa4157c69f055f19b415743e98c9a0fa632381fc855f1a5c157c69f055f1004157c675055f03f4157c491043d0ab60f182ad83ba10b214ec0c30439098e1ca826384c60a7622d8a9084c70754131c1ad04c718f4131c2af04c70ab4131c29d04c702a4131c1b504c70934131ca9104c7117c131c54504c71314131c00f04c709f4131c3f904c70f9c131c26307d30fa420cc41908d70e04235c7a908d711ac242ca7d090b0fc4242c0c1090b1a84242c073090b1ebc53c446b88be11ae32e846b837611ae3a8846b820611ae543846b892211ae060846b8cbe087220cc07f083304dc08643f995220fe622f83f98c7a0fe615783f9853a0fe605483f98d3e0fe612b83f983a20fe604383f987020fe637083f980fe0fe609b810c87d310541f4c6e107d317941f4c10d04710e5e3c487ca872b2574544434b95220d2e1f3834b92360d0e3db86e4867303f419cc1070673025419bc04505a50c160e886e085e715e454942f18afa0dba16fc0b703e50b5629e82d5950e0b5629882d594f20b5605b82d58a7e0b5629882d194f20af614c802e831b145c0c6c18d0a2101ee090807b80f6113a14dc08308950a5e44e8297912a0a5e372829787c62a1a135c16b052d098e54882638bbe098e1ac84a484b3049c10f42578d3e095e34b825787e2095e20082578f4a29f20eac24d03ab0a4c0eac1f503ab075412bc6f70f95092e188824b950e092e060824b92360f1a117c959045f2524117c2550f89089649582258f6e1f8a102c38b151107d6134876483ab0934144419b85362a1a0c2c383030b0e2432e418187b62a1a08ec47b043d020e54580838b8e1a4a040c6d901032c5c36d4071951601c6418807191821ada00fc36106d9004e2af80138caa1b5a003ca91000f) (ReplayFast.packedGroup 6 0x13e1bb804f92a6013e4b0804f92ba013e544804f9522013e52b804f9526013e215804f9bee013e345804f8a6a013e53c804f80b6013e0a2804f9876013e53d804f9d56013e249804f8802013e50b804f9e6e013e1db804f8ad2013e792804f8c5a013e237804f94de013e6d7804f8306013e712804f8482013e070804f84b6013e147804f836a013e1fa804f99ca013e697804f8182013e69b804f832e013e2c0804f8c5e013e326804f878e013e1f4804f8662013e6a3804f9a56013e019804f885a013e187804f8b66013e027863588be18d622e86358c3e18d66a1863594fa18d66a786358fc218d61738635801618d630386358bfa18d603086358f4218d631a86a58c3a1a9630d86a587361a9618f86a5863a1a961d186a59bb61a966ec86a589c61a9610986a5994e32f2215c68b08570c44215c3e30857008c215c8010857095c215c453085706d4215c18b085710ac352c0c10d4b1ab41e3468b950e1a2e039868b80461a2e53c868b836a1d12344c8310d75095e1f182568cef1b3c33bc6cb0d3d195666786558d6a3332319ca8b0c67295c319ca930c6729bc25bc241096d13a672884e9875e13a627284e88b6719546f040e992ba03a654880e9951203a61fc80e981d22a2a1fcc53107f314f41a8c07314f103a652b80e9952603a653780e992a603a64ae80e9929203a64ac80e992c203a654880e9951203a61fc80e98c9203a62d980e981d20d4633b83518e4a0d460a28351849a0d421fcc3f90c6716cc319c6330d131a6c074c3f101d30d14074ca7d01d311b4074c26101d303a41454633804618ce53c863380e618ce44a863387ca18ce0288633899e18ce22886338d1e18ce24f8633855618ce0ca818794f2061e24f818780a2061e05781878066061e0358187830e11521fcca7907f301cc1fcc89507f319341fccb1707f30f1c1fcc30f07f302bc1fcc63307f329f41fcc3f107f30fe4344c6990d1300cc344c1ad0d130f94344c0230d131144344c1950d13133c344c4170d1301ac344c68f0d130b9c344c2ab030f11740c3463388ee18ce13086338c661a261f886898d321a260d6868987ca1a26145868981f21292319c2610c6711dc319c6330d131a64344c3450d1311b4344c21f0d1303a4344c0ed0d130a34344c1d70ca518ce130863388ee18ce0d6863387ca18ce319868985161a26255868983ae1c42342c0e50d0b033c17e46778d3e19de34d8677836a19de29e867780462a1a33ac5a105c919c60e081fc8cc31a64330cb170d3519563fb8dde8c8729f4321c4170c8519160b182de8c871154321c1770c8706e410f464194f619063ab87e68c7f051400741838fd2060e0c18a78814b029416944e99d6613a22c5c3f70b17162c31fc26d0d9918ee2eb84a48b2f090c2cb463384c21d4a315cccf0c5733340cf4305835a0c12313c3f10181185e549861784c2195a305c3cf0c1711ec2554555906a1552304c6470b6517b61f286e488df3bf4237c46f0641171e49285c793221a522e2c6970b8b1b7c2e2c9250b8b246c2e2c2c90b79170e50f85c39436170e3d385c393220faa2d9c1b50b6706b434b459784aa0a4a2bcc07d0af315b42bcc95d15110a4614886108acb0c342b2c45b143515562078a888a8f02b42a3c64d0a8f1cb40f9417d94fa05f6087817d837205f610f817d82fa151e0bb86988a7f1e2429fc78f0a4f29f4293c4771525146e056851b8c9a146639681fc8933125c24cc3cf09330f6424cc2e70933115424cc407089d125e22684978896125e206845482770ffc225406780ce04ea1d6c489075b29ec1d6c7570c190a86029852e819b09a4066c2610dd1018603080cc853b0a74150c2a10d8d084e1508213853a084a1b8c2a107590a6614c837180c20dc21ccc06107330a6424c433b85320cee0308398804b009419d4493804a125a059c06101650dee030837a890f018424343a580c2124a194c06106510cae14c832a829f053c1d2451780c219021d7c2a1075d11c614e847089fb0a642aa44e9853a189a214c29d08511396150862a87570a841d5412580c2049614c812489c70a64648448b8532324a016c02d196112160168cae88d701b417343eb87e20fae12a8a7c86c70d8c376435d86ba2a2a186c46115210bb60a2877085d309a4174ca9305d31e5c174ca7d07d5050e0a18712801b29e4006c30d001b0ba4006c2ed001910661f185d2882706d436f43f988020fe6028869887a729ec1e9c58b0db90f2654583c9906a1aea1cec07d073b0e2c055439580fe0e562b18205840a02aa1beca8706fb14d43ae413b829604ea1b3c72115250d1e3ea86948667107c199c3d308a109de5408277828a0a220d4c277035306a4199c2e5066722c454b430587ca112a16ac9f1143d09ae36e826b87ee1ac2012c02d004b0e74012ccb5004b0094135cc9d04d72b5464f414f80c2053e0a7826b987a09ae61d826b866609aa156ce23055b1f7471242a19cee0a8615082ad950e0ab673c85ee854339dc150c5d71cf10a76774829d87fe3b9a016c02d0533321c14cc64d191101865b7806180c20a6654382998a822db2030cb6f00c301845b64025995e0092135c64106f9060e3a1818383062a1a12bc3610949032e29880ca83ab25240eac6fd03ab0f1c18240cb8c921a5a063c35f018f117c329408f8a6a))) (q (q (ReplayFast.packedGroup 6 0x5f64a4817d868605f61a5817d88a605f6225817d88aa05f60da817d80e605f6183817d8a7a05f6334817c869729f41a5ca93069709841a5c08d06970bb41a5c47706970c441a5ca87069714f41a5c34b06e30c1c1b8c1b906e319a41b8c1dd0cc10d2e53e834b95260d2e23b834b84c20d2e046834b85e60d2e262834b8a8a12aa1a1c953068725841a1ca7d06872a4c1a1c261068725741a1ca89068702341a1c2ed068711dc1a1c959068725241a1c3e706870f8c1a1ca87068714f41a1c661068707740db433386220cce1f18452863318e418cce1b0633188c18cce510633385c18cc6210633393c18cc3af0633384c18cc3b10633393418cc371063311c418cceab1d650bc606482d285db29f4176c47705db06b4176c3e505db190c22842b7854a1582154cc230553308428a42a785ce0a9e1e782a788e612aa131c71d04c718ac1e141e984ba07a61c781e99af207a61bc81e98caa0bc20c3cc23030f047c61040ff9d6203fe2148ef6803729e400dc36b0037006c24040c597de03160628bf0812b0e8c271408d87b2023622e824a809f013c046ca93011b295c545404f9522013e027808d92a602364ae808d929202364ac808d92c20236544808d811a02561a28095812a03fe0c380ff88ba03fe22a80ff860e03fe37e80ff8cd203fe54380ff83d203fe12b80ff88ee03fe07f8a7c83d3254c0f4c96103d325740f4ca8903d32a440f4c94903d3013c0f4c95903d302340f4c34503d302540f4c18703d311740f4c45503d30c1c0f4c66903d319240f4c07314f1061e4a48187809e061e0c381e986960f1a0c3ca91030f013c0c3c3e7030f254c0c3c95d030f25240c3c959030f25840c3c4ab030f11dc0c3ca89030f02340c3c345030f02540c3c4eb030f29f40c3c263030f2a2c0c3ca6f030f0ee4120408d95220236027808d87ce02364a9808d92ba02364a4808d92b202364b0808d95120236046818787e2061e04a8187830e07a622a81e988ba07a625581e98dca07a627581e983d20a9e13182a7835a0a9e0b282a7832a0a9e54582a794de0a9e07b828a84c70f9c131c6e504c70fc4131c36104c72a1c131ca8b04c70304131ca6f04c706d4131c28f0481092e153826283d319340f4c64903d311a40f4c2a714f1061e0c381e992a607a64a481e992c207a64ae81e9951207a654881e9809e07a64ac81e9811a07a61f881e9812a07a618381e98dfa07a633481e981fe07a632481e980e629e207fc2b701ff0ad407fc3e701ff06fc07fca8901ff2a1c07fc02301ff06d407fc31101ff0c1407fc6a101ff07a407fc3f901ff0d8407fc40101ff03fc125c2ed020107a654481e9950e07a601181e9836a07a618881e9860a07a635081e986c207a625281e98dca07a61a181e989d607a627081e980e607a620081e994f207a62c781e9849607a60f482a985021eba125ca7b0497157c125c6e104971dc4125c3e1049704ac125c24b055307f4154c60d0553018c154c5ab055308f4154c48905531904154c76105531dac154c2670eb1092e53d824b8abe092e370824b8c1a092e53d824b815a092e2d4824b8b56092e0fe824b80c6092e11e824b8256092e244824b8c82092e3b0824b8b16092e2e686a6830f254c0c3c949030f25840c3c95d030f2a240c3ca91030f013c0c3c959030f02340c3c3f1030f02540c3c3e7030f11dc0c3c4a5030f12ac0c3c45d030f11540c3c307030f19a40c3c361150d02561f3809588a202562298095836a02560d6824a811b0f9c046ca7d011b11b4046c477011b0984046c4a5011b12ac046c21f011b023404ac095030f11740c3c1bb030f0b4c0c3c0e1030f295c545404f9292013e4ac804f9522013e545804f94ae013e549804f809e061e1f88187868a061e53e818788da061e23b818784c2061e10f8187818e061e32e818781c2056e1ec815b88ba12aa070c1b901c32a4c070c47701c3056c070c0db0849013e545804f92a6013e52b804f9526013e548804f94de013e4ae804f92c2013e544804f809e038633080e1835a03861f280e1860a038619980e18046038622880e18632038620b80e18bc60386070818788aa061e18381878dfa061e25b8187950e061e1f28187835a061e0a2818786fa061e34881878d76061e15481878fde061e2808187830e0fd653c83f580a206521bec3e506fb18ec1bec4eb06fb0ee412042a98d1e0aa61be80e9855629e2070c3e501c31174070c5ed01c311a4070c36301c30aa4347404f9516013e52b804f9526013e4a9804f92ba013e4b0804f9522013e544804f8802013e02780e1835a03861f280e18666038601180e188a2038654380e1882e038629a80e194f2038605780e1893e038601980e1832a038603580e185ce03861538186809f254c027c961009f2574027ca89009f2a44027c68b009f14d4027ca79009f18cc027c145009f2a2c027ca57009f2a4c027ca6f009f0bb4027c04f01c335e4070c24101c3096c070c28f01c306d4070c3f501c30304070c19701c31934070c6d501c30fa4070c33101c310b4070c61101c3070c070c23301c31174070c76901c31c34179404f9516013e319804f81d2013e176804f9292013e4ac804f89e2013e242804f98ce013e0a7804f8916013e655804f998e013e65a804f9982013e670804f8cee013e667804f99b6) (ReplayFast.packedGroup 6 0x1c3622d8a1a8e030f9c33046f186360c1236cc16105cd1b3e0b686cf8f8e07ca365c7050f951b1e0c586c787ce12aa15fca1b057f0afc51046219bce188631086c79c06385a2fac3e70dc9175e2fa8a8086cb175c1b246bf94de286a35bc6ff0f95140e1ee8a7a85a30c44281420594f6081620a82058dde081603f8205962a081202bc07f00af157c02bc05705a11ad641b86928d5f116c5484041808208ea356ca930d5b043c352c4b105e51a4653e8691843e1a460bb869182fe1a7a1a5c56715110b0636b82c185821b8204cc0df013302641a544cf8aaa133a347c4850e2d1a2e3e5868b8dd21a2e242829284e309c4345c2690d1729f4345c7b1152519de033823c877f05141df42e982da0ba632381fc84b309f412cc48504b30ba41a7411980ce0962089c1130233103408cca890233046433bc40b0cef059433bc3ff0cef19dc345c07f0d17158c345c5670d1729e4345ca7b0d1702dc345c051005d19de33b868b94de2a2a33bc6f70cef286c33bc6d70cef1cbc33bc6770d17091c16546778c1a19de056867783e619de0fb8ad88b1b2b640fb43dd8ace183218dc3dd0635025e22a809785e6025e04b84f6817702ec2c6465b913a2a2a24bc4970cb7115432dcaf508a119460df81fe8c9b051414446419516190653585428b7716ec320c5b909ad150e2a18a8a825301fc0944639951618e634986398aaa0a6a1e1ca6f077504a6094860c829b08fc0a6c14d047504be6fc812f8fd637da05ec6ff075d028e53d80a3825e028e3d480a3870e028e05183c2814b02f405246358d2e18d624286358e0a0a22319c4750951177e2ef863386b212a220dc3f70835155e16685568c5f17ac317c255047d0e562af839486ab02a41aac0af06ab29ec1aac01314f1027e04f83548bdb01442f6c4010d2d084e24f8212837b06f454844ad890a12b2016c02d198d122e0168cc4829f053c245427597de09d65f8827581a609d613a8a7c862f22e418bc8bd152d05b632d816d82da29e2006c31700190e561ca8a7a8bcf1e5c39b43b5876a2a4a0adc15b152112de25b8a808b8f19442e3439d873a29ea13bc25304ed171629e873c8b7f02a43b8443392a610ca271c5310f5d01360268a90803f007c548433d8ca2138a05ac0b506790236206808c8b1712143c04131826229ea25cc4b909bd15de12d8577896a08f22b0c4c514490ece6fe83b39bfe0ece1d98df88a830c3425443b584de0ed2278c4c105cd138e4ab84e38f9e171a02dcdeb00b7379c02dce0100b737f402dce1d00b5107645b841c893f060c24fc577151106d622581b58bce06d2249c30d09271334249c4c51445121638081b5836a2a02238c4c508e310ac238c491152111b6540846d8f121ba2230c4c5144110b631e86fc88572a4c215c269078110a654084298f2e1ba2212c423151110663808419835a0eea1facd1d07eb070c68f43c394f60f0e123878c867b0d7c19ec45f06790ed623b83c4826704cc53d43b39bee0ece3f585be80b7386402dc3b500b7074402d43af80fe1b5a02dc46f00b7016c1d7ce4f09d10e8e1da83a389d20e8e72781d18c4207461d981d1855a384a0d8c1b103a3074436f413382660e8e56680aa86fb0664131412f94f604be123812e86c72a441b1c3630dc90dc62f68a9086970104169425784ae2a421a1ca9106870d8420c42ed94f60bb605582ed826a0bb61c4810c81271b94049c093095507ae027800e83bb14f40bec5c50181010e021803481db118425540db884a036e06d82f280d729f4035ca9300d7031c035c06b01db29f4076ca9301db11dc076c26101db254c076c95d01db2a24076c96101db2564076c94901db03b40bec65d02fb08640bec21d02fb0d140bec1bb02fb06e40bec2d302fb0d640bec17d03bb29f40eec47703bb09840eec2ed03bb11540eec33303bb2a1c0eec53503bb07740f5c3e709490776324869a81db29f4076ca9301db11dc076c26101db254c076c94901db2564076c96101db013c076c06b01db03b40eec64903bb036c0eec3c503bb29f40eeca9303bb11dc0eec26103bb07740f5c0e102b5077653e81dd88ee077613081dd843e07761a281dd82b6077653e81dd88ee077613081dd85da077622a81dd860e07760ee81eb950e095a0eec535069503b632480ed94fa03b654980ed88ee03b613080ed89f603b626280ed83d603b62a280ed868603b617680ed884a03b607080ed83ba03b618380ed843a03b625480ed86c203b607380ed81c603b60768371950e0dc63d7834b8cd21a6a1a1c47702b507ae53e81eb952607ae23b81eb8cba07ae10e81eb837607ae0dc81eb85a607ae21281eb86b205f61ec817d88ba12ba035ca7900d705f4035c0af00d7254c035c95d00d72a24035c07300d72584035ca7d00d72a4c035c26100d70234035c2ed00d711dc035c04f00d72564035c94900d701ac0f5c2f303d710940f5c4c503d7036c0f5c34303d7031c0f5ca7d03d719740f5c21903d708740f5c34503d706ec0f5c66103d70b4c0f5c54103d50d0e53e834388ee0d0e1f383438a8a12aa035ca7900d729f4035c30700d706e4035c16100d719a4035c1dd00d7087c035c66100d701ac1a1c541006505f64a9817d92c205f653e817d952605f6130817d92ba05f6544817d94f205f6046817d88ee05f6027817d92b2)) (q (ReplayFast.packedGroup 6 0x4b61e18a8081bf2a0406fca8b01bf29bc06fc6f70775011e0348234802f2a4400bc595002f169c00bc017008f0db4023c6af06a5005e549801786da005e25a80179526005e3ae801785da005e0d680178c8e005e134801786da005e12880178b46005e53c80178b3e005e2d380178b2a005e0568017864a005e5438017853e005e00b8047808e037e13d80df84c2037e10280aa808f1d74023c36d008f09a4023c251008f011c06fc45b09bd011e3ae804785da011e1b6804784d2011e05680478b46011e53c80478b2a011e2d38047864a011e5438047853e011e54980478c8e011e12880478b3e011e1ff8047886a011e15a80478b16011e1e2804789ee011e096804788ea011e06f804785a6011e0b08046802f2a4c00bc251002f096c00bc0170817116c26f432595260c96128832584b60c9622d832595160c9626f8325886a0c9619284f685db1d74176c14505d90d4e5458353852e0d4e52b872685db0db4176c75d05db0944176c26905db02b4176c59f05db02ac176c28905db25742e540179526005e25a8017886a005e15a8017878a005e23a801684d31d74134c14504d10ad654982b588160ad62028630840b29f4102c707040b1214102c59f040b02b4102c07f040b162c102c2c1040b256c102c479040b0fc4102c5b5040b0ad4102426986da09a626d826881372a1c04dc3530137026c25242698b2a09a62d3826984d20bb654582ed852e0bb654582ed95260bb652b872684d31374134c26905db1d74176c48105db1214176c64705db0f44176ca8b05db0db4176c25105db1774176ca7d05db0bb4277c75709df13cc277c4ef0eb3114c3acc65b0eb30c6c2644757851a1d5e53187578f2e1a2a176c36d05db00dc176c75d05db1204176c48505db191c176c3d105db0db4176c25105db167c176c0ad05db09f4176c45b05db0bb43abc95d0b950bb625a82ed85da1d5e23a8757885e12ba32dc65b0949177624085dd890a177632385dd87a217761b685dd88b6177623b84aa89bb13741b644818eba12060a2848080db08e4036c06d047512061b684818eba12061288481851212061b6848189b6120626e848195161206134848194de12063968481950e12061f18481852e0a6a1e4c0090e050c9620e832587922a2a18ac315064b1d5c192cded06490f2644a83c886e71d641b9cce506e5005e08685dc802329e4008c48100230dac008c011002f005c54a432586260c96701832583060c9670e8324803b007453c432580020c922eec5dd0ecb01b411c475f87c62a423aeca810ebb2a2c3aeca6f0ebb1bdc1dd446f88de15a2109c61b04270c74109472b8c360c7618e872a8eb72a443adc47701d91c661b987588a0f186c283c25d0a0f0c74283c3150a0f1cac28346d981660c021becccf06fb0df466640ef81be03be077842a8d4711dc252463185e618c623982e68b9f0c543ab45718dee15c21fac16b0db10db6545836d86da0fd653783f595020fd612683f4856b173c15ac2b50d79141e3ab829c87eb0db41faca8b07eb295c1faca9307eb29bc1faca8107eb096c1fac14505190db64ae836d8e62286a1adc47701d90cbe1f886a284d309a4197ca8b065f0cbc1adca8b06b720dc1adc5a706b716541adc95106b729ac1adc2c7143d09a6545826994d609a61b682698b4e09a62ca826986b609a6549826984d20fd612d86e887671bec283418383060eca04acc6701290c6638c831883d30fd40f4421387ea084e38c821285330fd414ccc6705310e6663383988677319c19d430198ce0c02189c183062504961fa812598ce0492005c18300150dbe1fa836e804b0094318c3f50c6116161fa8585804a16123acc3f51a4d1d5e0c18dd68ea31c64726402d805a337a0a7c14f19591d160168ce08e870fd4695473f87ea34ba395c1831bb118860c18dda8bb31c64727450b8e323942274c14f19550d6e545835b906e13a20afc15f06b705a4173429f86b60a7a09cc1390951011e53c8047808e142a14fc29f0875172e03f856c86db2a2c1b6c5cb06db29dc1b6c83706db169c1b6c59506db1a4c1b6c2c706db22541b6c89d06db17641b6ca8706db0db4310c951144d0db6186836d8e560db62fa836d86da14e2163c6b9058f144c163c27905c9026e04d82c68b972a042e5c145051913a62748a8a8a9f018c2a7c065047913a653087d2893f02842e5429d8e320a766f8829d9bda0a76703829d9c360a76311829d80020a76274829d853a127e727849f825e1882245c477043d02ee05d81f887472fbc1d1cacb17e10c9638c83259c320e8a051c07f0147158c051c0a315110abe1928a7c82f32bfc27f4025805a00966728024805b053c016c02d02f332ac0bcc2af02f329f40bcc48b02f305e465a42af829e0abe01682af8aba32aa0c1c49f03072a1c0c1c183055f0abc544414f98ce053a157c54f055f0abc53c473d87fe0a6a237c46f0c591cde33287378dea1a8200ec36b003b007424044e59d32139620e8e9a875737c41d5ce050757381c1d5cdf707571fac6f540ff89ca03fe1d580ff9d6603fa396ca8b0e5b22541ae442193d21082074c7d901d11c7e09f82368e37101438dc40b05cd0f761ee8a7a8e33392438cc31b1c8d1c5e50d82448e270a24389c2930e271bdc389c1f50f951c4637d86d68e1f07fc357470d861a) (ReplayFast.packedGroup 6 0x10a62268429950210a620c842987ca10a614b8429894610a62148a92889b05c4226c22d089b2a04226c419089b1134288c42915251136123844d855a11361f2844d894611360f9844d82ca113622a844d8dc61132251c30d09471174251c45506490ebe1d78a80845b05c4116c22d09470a5c251c1450947003c2b2422d828a08b6007822d887608b653c822d845a128e29984a3950e128e2b2801e845b091c116c1ad045b0a4c116c25b045b2a4c116c00f045b10ec116ca79045b128c116c5e1045b16dc116c721045b003c116c247045b10ec116ca79045b0f94116ca1b045b0c34116c22d0a23024c288c6cf0a23028c28844a38b26128e2d287208877091c21dc56505e905c60548171952205c60b8843b950210ee123843b8876128e24284a3828a0a2209ec29b027b04f4226443b82e210ee540843b848e10ee31f843b8876128e25185ef86c217be54385ef8db217be18685ef943e17be19881dc894705c4251ca810947091c251c43b09471bb4251c63f0ac910ee3b6843b848e10ee003843b845210ee0fc843b861a10ea0b8c0a902e10ebe37b84a2846b0d745434171846a05c654881718c4a05c637b81718bde05c63e581718f2e05c60b88a9287032a241c0c381026d05c637b8171848e05c61dd817186c205c6197817186b205c626e81718c7e05c63518171950e05c6345817186ba05c61868171951205c60fc8171866205c60e08171875e05c22f7c6f70bdf091c2f7c3bb0bdf17bc383c6ed0e0f0c34383c68b0e0f137438946ed95221bb637286ed86620f42371c31b0d2508d605482358dee08d61918235952208d61dd82358bde08d644a8235852e08d65438235861a08d61f18235884608d65448235862208d650d8235846a07aa36cc63f143517be1dd85ef952217be12385ef8b1e17be31f85ef880217be2b283bc864717bc37640ff81fe0c8a356c7df0d5b000c20e46a384b60a4a345c68f0d171bdc345c3bb0d17003c50d46258dee189605486248c730b4c31cc7e105b5189653e86258c7218960db8625848e18960fc8625861a1896312812c8c7305141dd42bd857a29e2312c00f1435160e186858387ce12aa1bbc74506ed00b601685828c471d142c1414f829e330a274c14f19810cae2748cc086030c04195437786ee1cfa2c1c5830e7d0dd61ba87428b0316043a146218d160a320ebc5430c7103560eb80d4853b29dc14e41c9839229f204dc09b1521025e04b8a928b97172c540432d84f20cb223fc55f08fd17d63518a908147157c051417982f20f1208cc1050231031e0638a908bbb0c6c423413982722a422ecc30d0be9172e3c4834e83a334fc0e8ccbd03a117263c7834e875738141d5c3ab1bf10a161fb8285850a17262e486bc87df2a4c1f7c5b707df152c1f7c0dd07dd0abe0e182af840e0aba285c6230a150c7e18f8620853b1bfc2e541778f420a7208eca7d023b05dc08ec11d05cd173674c85cd9d36173646485cd91862a5a0a6c14d05cd172e3cb87ca890f02dc243c1630a990e96048857c804f121c013c02707490ec612a83b1836e0ec636f83b18dde0ec22abc5570c41169e06887cc855b0574156c1bf03f90006312800180020ab61568e1a85b72a2416dce2505b511fe03f847f8ac611fe23f8a888a9b091c2a645a38e9e168e17285a397de168e2e68bf08763179411e41d199ae1c6207fc31301ff060c07fce0301ff386407fce1301ff074407fc3b101ff176407fc75101fd165636d859596221b7a2b0c55f0c31155e30e831e89fb279c50f44f393ce13ce4a28a2489df1a5c277c6a109df0ae40ea44dd8dee0efa232c46503e5129e49584a78a6a1a5a15ec0530579036606c8a7c890327ac513447191061c8221dca810877093421dc007087718fc2b0439b897a0b4a04ac39b01290b6e16d829c88172a24205c95d05c10f0e36c84fc865b0b24196c763065b076c196c1af065b28cc196c7b3065b0da4196c32d0f690e7e0cc82e6873b2a2c1cec0dd01150e1e3d4838780061c821b6c47d094d072628f81c9843a07221a9c0dd01150cbe1ac832f86be0432192c451064b0ffc35f410982121ab2176c5570dc50ad6334832e84d31c6c2504091860213f200bca91002f0ad400bc5a3002f29e400bc0170123167c048c0ad01230c94048c09104d32a24134c145073902460488269952609a617682698b4e09a62ca8268864b093415a4091856a0246048825a85db0ad4176c09105db2a2c176ca5705db2a4c12d42b5856a0bb604882ed95020bb628f86e8856b2a0415aca6f15150946152843a81bf27a4512409181be02462d1809194f2024600b80919512024603e80918b3e02460568091812209461c5825184a20ad60a280aa8123037c048c1450123037c048c5a3012329e4048c01701232a24048c07d0123167c048c0ad0123024415ac24d0155024615a80918b4e02462ca809184d2024600b8091951202463238091856a024606f80918b3e0246056809185da0246242809187a202461a48091952602461c380918506024609880918d160246086809188ea0246049809181da0246252809194420246048847085db0a4c12142b581be0ad60a282b581be0ad654582b594de0ad6126828c84d32a2c134c72104d3220c134c29704d30b94134c30d04d327a451042358d1e04ea102c39f0639))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e405ec093017b125c05ec6ff017b02f40b2c16702dd04763868a9081bf06b404140cb9502032e0a280cb8106032e54080cb849a032e0d682888107020c548409b88de2a4a041c0830137189404dca810137026c065c145001d026e540809b849a026e041809b94fa026e02c809b828a026e3f2809b86822a4a041c08301371bdc04dc0830137121404dca810137093404dc1450511020e02c80838106026e3c487ca81072a04041c0830137051400740838136020e5408083849a020e04180cb800e032e05480cb892607ca041c05901070934041c70d01070b7c041c2cb010729e4041c6df01071acc041409b9502026e126809b8136032e00380cb898a287a04dc16d01372a0404dc05901370b5404dc6df01371acc04dc083013729e404dc0b701370f4404dc70d0137051404dca810137093404dc1f90137070c04dc349013707d404dc2070137286c04dc4ab0137062c04dc2af013715bc04dc98f0a95020e29880838196020e350808387e2020e1598a1a80b3020c02cc95300b32a4402cc0df00b3016404dc09b023b29f408ec487023b29e408ec083023b091c08ec0a9023b29f408ec1b7023b0ab408ec57b023b117408ec4cb023b124c08ec6ff023b095408ec23d023b165408ec19f0239037e04d80df94fa037e12380df9502037e0a285d68137037c04dc0a90137026c0b2c08302cb1c140b2c05902cb037c0b2c0a902cb026c0b2c24702cb0eec0b2c7cb02cb0efc0b2c27102cb06b414940df8106037e02c80df92a6037e06f8165952205961918165912a0596543816587da05963728165861a193a06fc08301bf037c0b2c6ff02cb091c0b2c0df02cb12140b2ca8102cb051414440df8106037e4a980df81be059602c81658106059614e8165899605965498165835a08b206fc05901bf020c06fc6b501bf2a2406fca8101bf091c06fc16501bf0c3406fc64501bf29e406fc0a901bf051406f4165810605964a9864e81bf091c06fc28901bf0d2406fc18f01bf166c06fc1fd01bf089c09840bb87ce1b9202cc08300b302ec02cc70500b3016406fc24701bf037c0b2c12d027b051414940df8106037e05d80df8a3e1b2a05dc0590177091c05dca8101770514144405981520166123805980b202ee53e80bb836e02ee0fc80bb861a02ee04180bb92a6286a02cc0a900b32a4402cc059017712141dd405980b202ee04d80bb810602ee12380bb850e02ee05d80df861a037e0f980df844a037e0b680df8c6a037e20080df8b1e037e19180df86c2037e2a18a868177016405dc09b01770a1c05dc00f1435026e123809b9502026e003809b828a026e262809b801e026e1a4809b8452026e0fc809b861a289202cc48500b304b402cc08300b3111c02cc09b00b3016405dc2870177003c05dc4850177020c05dc247017702ec06fc30d01bf07cc06fc16d01bf1b2c06fc6d701bf104c06fc79301bf1e5406fc15701bf1b9406fc52b01bf0c8c39140bb850e02ee0078a1a8137091c04dc09b017707cc05dc30d0177016405dc2870177003c50d409b80b2026e143809b8106026e123809b82da026e31a809b813602ee14380bb801e286a04dc30d04490166540805980b2026e0a2834880b3091c02cc08300b3016404dca81013709ec04dc00f013707cc04dc30d0c9d0166242805982da01661e8805982da016654080598106016604d80598646016632d80598dca01660c58059861a016602c80bb828a0d2202cc89500b32a1c02cc88300b3223c02cc32300b3121402cc25500b3096c02cc27100b309ec02cca9300b30fbc02cc00f00b3037c02cc6cd00b3289402cc2e500b3197c02cc66d00b31e9c02cc33500b31efc02cc7c300b314c402cc69500b329e402cc2a300b3016405dc4490589026e0b6809b9502026e242809b8106026e123809b828a026e25b809b8692026e09e809b8a62026e29e809b94f2026e0b6809b890a026e041809b8892026e0b2809b813602ea09ec2710279059603e81658d6a2a2205dc9530177091c05dc0bb02cb04d40b2c13702cb193c0b2c4d502cb0c340b2ca8902cb07e40b2c1c10f5102ee12380bb822a02ee11380bb821a02ee22f80ba827b2a4c09ec7bf027b18d409ec963027b13cc09ec7a7027b0b3c2c140838152020e548808382e2020e09e808394fa020e12380838af6020e186808385c2020e18180838a9a020e0b2808382ba020e0db808387ca020e22f8083864a020e5108083810610a62628429864610a62528429824e10a623e842985ce10a6086871e8107091c041c57b01070f94041c30d0107286c041c3ff0107020c09d42e182e20b8609e82e194fa0b860c7854c846f2b9c11b422d848e08b60a286a2827b2a4409ec22d027b05c409ec2e1027b04f4214ca8108531bdc1df42f582ca0bd622e83d685c3017c170ca8705c304f4170c2e105eb2a0417ac24705eb0ab417ac3e505eb10a417ac2f508770f5c21dca790877059421dc40b0877125c21dca9308771e5c3744429950210a61f28429894610a654984298f2e10a637b86e685c31064540413d87ca04f60a2813d8c7e04f602f813d950e04f609e82e18aca0d8a09ec1ad027b18fc09ec247027b10ec09eca79027b0ab409ec3e5027b0b8409ec565027b0f5c09ec165027b1cd409ec13d095508b6123822d82e208b6156822d845a) (ReplayFast.packedGroup 6 0x3d600f80f58ae203d654580f5803e03d653780f581ea054e0a981a7890a069e34781a78832069e09681a78c8e069e0f581a78aca069e51381a783ba069e543834282a72a2c0a9ca6f02630ebc098c4dd054d03d654580f5803e03d600b80f594de03d618680f5932603d619380f5865a03d624280f5883203d609680f58f9603d62e980f5850603d61a180f58c8e03d607a8131950e04c629e81318e5a04c60608131865e04c62f08131951204c60f3813182a604c60d3813182620b2e34982cb8d620b2e41882cb87ee0b2a196c327065b2a2c196ca6f065b0ebc196c2430e250c9e07c82ae862714fc07642f580d61b7a170c4c506590b7e54882df87ca1d6a162c53f07890aee2fb82bb8b0e0aee6a882bb86de0aee2ae83a4854f093438942139c1e084a0b4c169054f103437942a39e4a026a05dc04d05cd01de03b8a908157169c53e40778dfe01de5368077877e01de15d8077803e01de1538077815201de17a80778c8e01de16f8077858a01de4a980778dfe01de536807781fa01de20080778ae601de14e8077817601de5438077854601de029807794f201de1708077815601de03b83138b521582170c95305c31bfc170c07f0dad0a9e54582a785be0a9e15d82a7858a0a9e4a982a794da0a9e26582a78e260a9e17082a794360a9e22d82a788860a9a170c01f05c315c417042f5858a0bd653682f595160bd626582f58d6e0bd628f82f5835a0a4a170c95305c329b4170c2a30dc90b7e19182df86c20b7e1568a868597135c30c42bb803e0aee32382bb85be0aee00f82bb92a60aee37f82bb8dbe0aee4c882bb861a0aee53682bb95160aee16582bb85760b861a18a8685bf0d8416fc36505bf0ab454342bb81820aee49582ba85970f9415742bb857619ba162ca8b058b093426542af861a1b92156ca6d055b2a2c156c83b0d250a9e50d82a7944e0a9e26284de8547136c50d401f803e2a2a14ec92b0a71048e3728123824612a213bc4ef0dad09c60ee8a868137026c1db42698ad20eda129c629076d044e0898468845b329c0a7421b86b218ca0c1c2a7152106064f88a1c82e70b4c0b9c1bf012d05c64a5817192b60fc20b7cccf02df33340b7c62b073d017e29e805e82cf01b4179405f80be059632581658c7a05961f881658cd2198200fc01f02cb29bc0b2ca8102cb295c0b2ca9302cb051425b405f8d2e017e193866880970c8c371401f803e012e129804b8096017e242805f8dee059a025c0a90097017c025c01f00972a44025c45b0097094c025c4370097012c0b2c16502df137c0b7c4bb0e05059620287028097007c025ca910097116c025c25300970b2c025c05f00970f9c025c04b02cb0e0c0b2c38902cb05940b7c4a902df0f8c0b7ca8702df0f6c0b7c89502df02a40b7c1f902df1a5c0b7c40102df04040b7c0bf066d059e3268a8082cb0c8c0b2caf1030105762d68a8680bf02a402fc01f00bf2a4402fc45b00bf094c02fc1f900bf1b9402fc32300bf024c02fc36100bf0d7c02fca8700bf017c0aec1c102bb0b4c25e405f8196017a025c0a90097007c025ca910097116c025c253009707cc025c18f0097012c0aec6f704ed050e20484b88097007c025ca910097116c025c25300970f5c025c16d009702a4025c437009707e4025c2f500971914025ca7900970574025c3e500970d8c025c4ab0097024c025c6e500970d84025c35f00972a1c025c3db0097050c025c6d70097158c025c47f00972a24025c04b02cb118c065415d803e0576548815d88b60576129815d87ae05760b6815d8c8a057653c815d92a605761f2815d8dca057636b815d88fe0cba0a1c3ff0287137c0a1c14302bb1b8c229413d8bbe2a4208ec47304d103ae15e8a88818b2fbc062cbf1018b03143b940df8afe17e2065c38b0197103c26f40bd877602f63e580bd83ea04f2041c31b0991017e1ae8a8880b30c4c0c1401f8106007e548801f87ca007e065801f8dee007e00f80599522016602f80598956016602c80bd819602f629f80bd8c7e1b9a02fc05f017b1bdc065405f9522017e05e805f80be037e00f80df8106037e02c80df8196037e4a980df81be03ae25180eb82ba03ae08e80eb94fa03ae23b80eb8bea03ae0dc80eb82e603ae10d80eb81d6065208ec059023b172c05ec63f003d017e041805f835a017e242805f9522017e02c805f8196017e02f80bd895602f629f86e680bf032c02fc68f00bf2a4402fc45d00bf016402fc08300bf007c02fc1ad00bf121402fc0cb00bf02f402fc0a900bf017c08eca87023b037c08ec11d02cb11dc0b2c63b02cb05940b3c6e702cf1a4c0b3c51f02cf190c2194165810605960d6816580b2059624285ca823b016408ec485023b020c08ec1ad023b172c53e40df9526037e3c786e6817b2a4405ec45d017b020c05ec01f017b06b405ec485017b016405ec0cb017b11b405ec5c9017b0d3c05eca93017b14fc05ec51f017b196c05ec643017b10cc349401f8196007e37b801f8106007e548801f8196007e02c801f87ca007e05e801f8956007e29f801f803e0d3a05ec70d1521007e126801f8106007e548801f80b2007e065801f81be007e08e801f8c8a007e53c801f8152007e00f80bd828a02f61eb80bd85ea02f654380bd881602f61f280bd817a05961a08a92817b057405ec16d017b)) (q (ReplayFast.packedGroup 6 0x8d212cc95904b306b412cc48504b31b5412cc55f04b329e412cc07304b3030412cc08b04b30fc412cca3300d5091e200824787f203f211ac959046b1bf411ac235048f0fc4123c2b9048f29f4123c697048f03541f442358d3208d635082358c9208d633483508443254c2b241d592a61b7a0e7c6f7077506ce0c981b3839e13520bac2c902eb06240bac61102eb0a540bac77502eb05640bac36902eb14540baca0302eb28140bac48d02eb18140bac6c502eb05d42ff4173951605ce37b8172834f01cc53c419d8a3e0b120a5c19f033904660a5811982320b9a0c9c95d0327159c36d4185874602ca0b9ca6f02e70eec12041539be20eaa0a4c48b14f904ce11e81338a4205ca098c2410f0504b6540812d8482001a090ca9102430fb40d94115824204560a4844e8227254c38841038f1e1f2a07ac163032902f60e282d881730f0c2be40a799ae029e0488cbe813b02e414f407d833e0e7a03bc73d143500ee548803b951600ee537803b807601de37b87ca807b0d84339403b951600ee537803b89ba00ee01e803b80fe00ee00f803b815200ee545803b94de00ee323803b8dee00ee01d80778b1601de4ae8077951201de03e807794f201de2718077883213ba01dc6f70077007c01dc647007700f401dc07f007700ec03bc077013b15b404ec2c1013b0ffc04ec95d013b256404eca89013b0fc404ec023013b2a1c04ec0c1013b0f9404ec01f013b191c04ec6f7013b00f404ec07f013b02a404ec03b013b0b0404ec56d013b256404ec3f1013b0ffc04ec077013b257404eca89013b008c04eca87013b030404ec07d013b29e404ec797013b2a4c04ec13b013b114404ec417013b107c04ec2eb013b138c04ec2b5013b0c1c04ec455013b178c04ec45d022500f6545803d94de00f626e803d807600f600f803d813a00f6054803d81ea00f6545803d94de00f6323803d8dee00f601e80a7814e02f607e80bd880202f60c980bd8ae602f635080bd87ce02f615c80bd8cbe02f637e80bd8aca1b92053c6f7014f007c053c647014f02a4053ca8b014f29bc053c361014f0cbc053ca87014f0eec053c419014f029c05ec283017b030405eca89017b04dc05ec66d017b197c05ec38b017b1bf450d403d8dee00f6545803d94de00f61dd803d848602f201dc01f007702a401dca8b007729bc01dc64700771bdc01dc4dd007700ec01ec07f007b00f4081c58b02072574081ca89020701f4081ca790207138c081c41909dd00f653e803d951600f637b803d94de00f626e803d8b2e0eea01dca8b007729bc01dc4dd00771bdc01dc01f0077147c01dc03b007b0f9c01ec3e3007b0f9401ec573007b2a1c01ec5d5007b125401ec153007b2a2c01eca6f007b137401eca7d007b1bdc01ec597077500ee545803b94de00ee26e803b8dee00ee00f803b8c8e00ee53e803b8a3e00ee04e803b815200ee07a803b826200ee0c2803b88fa00ee23b803b952600ee0d3803b81fa00ee081803b880200ee01e803b832600ee096803b8ae600ee099803b877600ee141803b835600ee09b803b89aa00ee08a803b821a00ee03a803b8076075622c81d587fe286a0d3ca8b034f29bc0d3c6f7034f0c8c0d3c3bb034f1ac40d3ca33034f18fc51341859516061653781858dee06160a98185895e06161dd81858c7e15920a9ca8b02a729bc0a9c4dd02a71bdc0a9c0a902a70c8c0a9c36102a70d7c0a9c35902a70cbc0a9ca8702a7038c0a9c3bb02a70d740a9c283070104c6545813194de04c626e81318dee04c653e81318b2e0eea096c0d1025b030c096c185025b1ea421240e381b20b4a053c323014f0d8411a409d95160276537809d82620276242809d8f96027600f809d8c8e0276098809d890a02764c8809d861a027604e80a787ce029e1f180a787ca029e34b80a7950e029e29a80a794f2029e07180a788f2029e00480a78e06029e053812d848e03b60b0865081c70274071c3e301c72a1c071c13101c71214071c01f01c7191c071c3e501c70f9c071c69701c714d4071ca7901c7029c071c40101c71a7c071c99101c70f64071ca8b01c729bc071c25901c71a3c071c0f501c729f4071c79901c703f4071c49501c706dc10f409d803e0276323809d95160276537809d82620276347809d890a02764c8809d861a027604e80e38776038e20c80e38506038e1a180e38ba6038e54380e38646038e19780e38f82038e4a480e38b16038e20980e386aa038e16480e3826e038e1ed8a1e813b007c04ec313013b191c04eca8b013b29bc04ec131013b096404ec68f013b121404ec993013b264404ec30d013b29f404ec2ff013b0db404ec1b7013b03b404ec323013b0d8404ec32f013b11dc04eca87013b2a4c04ec3bb013b106404ec35d013b0a0c04ec0c1013b2a2404ec23b013b0e1c04ec09d01c701fc071c58b01c704b4071c91b03a9027653e809d826e0276071809d813a054e02581538442054e072815385f61e62098ca8b026329bc098c6f702631374098c7cb02630eec098c51f02630934149412d950e04b637b812d803e04b62b9812d8a6a04b653c812d80fe15e2038c071152d03d654580f594de03d607a812d864604b644a812d950e04b61f1812d826204b6242812d8d1e04b609681538ba6054e157815388b6054e0f58a1a82632a2c098ca6f0261) (ReplayFast.packedGroup 6 0xa7614e832780e62a2214ec5c505390c561b08314864b2a4c192c4f709690c66141831986322a42156c32305590c6601f8782855b0d84156c2ad150d04de03481fe826b01fc09ac137026b04d418cc38b079502761c4809c839337b40e44315869a2a1a08bc209022d0c4e2628a20855700ec155c61314f504fe544813f94f204fe1558356815302a409f42ff8c622a4a0cec78f0339050e1bf814285f71bdc1cb41178416045a177ca9105df0d842e942e983ea0ba63c7828e858b090c2eb427f8ba21b7208bc11704ff0b1453d40178b3e005e00b8a7a847f0f8c11fc31b027725e409d40a78bfa029e30080a79aa2029e69f80a78aba029e053871883a30c040e8c1d10575075e54581d7906614920c0ca93030313d40c0c4f7030311cc2784169950205a6130828e82bf06042a54077847e001a020c0450081011e37b8047808e01de3e5807794de2a2a023ca91008f1bdc023c04700ef0eec03bca6f1515011e01d80478f7a011e0238077807e01de2818077951201de0d6807794f601de1f280778c1a01de2af807794f201de039807783ae0d8a023c03f008f147c023c03b008f0f74023ca89008f1ef4023c1ad008f29ec023c3e5008f1bdc023c60d008f1a34023c55f008f29e4023c051008f01cc023c169008f1b94023c093008f12ac023c365008f0d7c023c04b008f14fc023c27f008f0ab4023c13b008f101c023c077008f0ff4023ca1f008f04c4023c2e9008f1454023c991008f049c023c4c5008f1b7c023c15f008f0b9c023c14b008f011c0ca42ed8dfa0bb627e82ee85a30b4454442eb95160bae5378692824b1624092c12505d717cc6bc429194f60a461ff829184b20a46207829085d316fc174c16304410b660358a1a85972a24165c94b05d905de54481779c4a05da162cc23058b1d1c61040a1814219c20e4ce03039338040e4c12f1bcd030e53e80c38186072215aca8b056b29ec15ac835056b159c1d042b195160ac64458542854f0dfc26f429f95220a7e1ac85fa827f29ec09fc0ad027f02bc09f429b8a860a6e378869284ff0ab413fc6f10d250966207834a84930e14169405b950e016e6fb805b8b66016a05cc5170173025405cc4e90173336c05cc5810173329c05cccbd0173335c05cc7190173351405cc5fd0173180405ccd4f0173350405cc36f0173034c05c42478632026a11fc30d047f133423042378b1208de1c783148333164433a414b8332052a11ac417046b101422842218b1a07ca10bc78f042f29643e541fd857207f636b81fd8dc207f616081fd856216f20e7c11505f9071601f81c58a6e071612481fe8323127c0c8c2d3032307140fb403f807e06465378a8a82e713842294167846e08fa0a4c16d029302b428c413f94f204fe2af860c823729e408dc0af05d103be53d80ef8b42183202aca7d00ab09540a4403f82e600fe22d803f807600fe53d803f861a00fe0e7803f844200fe02a803f850e00fe50d803f8a8a00fe01f80ef827603be18d80ef8d7203be28980ef84f203be077811b8256046e36e811b94f2046e056811b887e046e0cb811b839e046e02a811b850e046e22d811b8442046e545811b861a046e01d811b94f6046e01f811b864a046e50d811b87fe046e14d811b81de046e095811b94f2046e308811b8846046e544811b8dba046e2a2811b8276046e18d811b842e046e163811b80e6046e31d811b824e046e0c5811b8322046e35c811b84f2046e1fd811b898a046e13f811b82e6046e22e811b8942046e19f811b85ce046e549811b89da046e09f811b9466046e460811b918a046e11e811b8406046e0db86c281df116c077c03b01df29ec077c54501df0c34077ca1b01df073c077c22101df0154077c28701df00fc077c4c501df0ffc077c27f01df05cc077c45f01df1174077c77b01df03bc08dc5eb023701b408dc23b0237128408dca9302371bdc08dc5370f9503be22d80ef951603be11080ef839e03be18680ef943603be1ff80ef80aa03be14380ef807e03be14d80ef911603be54380ef804603be2118a88807f2a2c01fc3e3007f2a1c01fc08b007f123c01fc1cf007f015401fc27f007f1bdc01fc03f0f95015611a80558922015624d8055839e0156110805582e6015622d80558076015622f805588ba01561868055943601562a28055857e01561ff8055898a01561238055890a01560d6805584fa01564ac80558096015622980558f96015608d80558f2e01563c4805587e201561798055885e01560b380558a9e015628a8055837e015607780558256015636e80558c22015616980558a36015603f805580aa1a8208dc4c50237073c08dc1730237117408dca7d023701ac08dc5e70237035408dc78f0ced00fe22d803f807600fe53d803f8a8a00fe262803f861a00fe50d803f839e00fe0b9803f88be00fe22e803f946600fe549803f80d600fe215803f85e600fe3c4803f8fbe00fe2a7803f80da00fe001803f807e046e0e2811b823607f620e81fd83fa09662d786dc848f04ec025423588b608d61868235846a091e2118a88846b073c11ac173046b08d4123c293048f147c123c6f70f9508d60e78235890a08d6186823588b608d601d823594f608d615f82358a8a08d650d823582e608d63e582358b7e08d612c8235848e08d60d68235890a08d613b82358c7a))) (q (q (ReplayFast.packedGroup 6 0x2760ab809d80760276540809d84f60276548809d84b60276549809d966202760e5809d849a0276051809d94f2027605b809d8586027650d809d826a02760ff809d821a02760c7809d813a09c2121c03b04872a04121c01f0487191c121c2c504871214121c15704872a44121c25b04872a4c121cb3104870f4412142c580760b1654082c5849a0b160a28288858707ac2b242439522090e0f582438aca024a0abc03b02af2a040abc24d02af0a340abc03b02af05145404071807601c65408071848601c61758071807601c65408071828a01c6186807180e2055e1a18a8680e32a2c038c03b00e32a04038c01f00e30c64038c72f00e307ac038c41300e30bd4038c2c500e329f4038c7ed00e31aa4038c2c300e30b24038c4b700e32a4c038c24300e30a34038c1f500e312fc038c15700e3295c038c2cf00e31524038c58300e32314038c0710c110c6601d831995020c661218319835a0bae1758288862b2a4c18aca570d010bd601d82f595020bd612182f5890a0bd614482f580760bd60a28a8085d700ec175c14515010b4626282d1896a287a162c03b058b2a04162c145058b00ec162c2c5150101c62ea80718a5a01c629d8071864601c20f5c03b03d72a040f5c14503d700ec0f5c1eb15010b0601d82c1849a2a02054c0a903e50ab625e82ad881e0a9a14ec45b00ed09ce120827384e60a76555857a842f1bdc10b429995020a6612d828e852f1c5c14bc25501f90a4e24f87ba850f0704291428395160a0e41a84c884fb121413ec6f7051508de2418a7c829f00b40a7c517029f02540a7c0b3029f0c040a7c14f046f336c11bc581046f352411bc33b046f32fc11bccd7046f1c6411bcd45046f181c11bc61d046f0c7c11bc585046f187c11bc00b046f15f411bc36f046f350411bc601046f186c11bc31d046f37c411bc615046f054c11bc1d1046f08dc13ec33b04fb15f413ec36f04fb0de413ec29904fb15746a84219923610b20edca6f151504961948125812204962be812586de04961bc812483b308640ecc70904390676548819d8ba60676255819d8646067623b836682a3095414640fd81fa0a4a081c3150d2503f6007828c81872a2c061c30d052d02d637080b5858216f201ec359007b11d4257400f801e00f65378a8a801f003c01ec319007b121401ec287007b0c9c01ec1ad007b09f401ec283007b0d0c01eca87007b00f405ac323016b176c05ac5c50d2d00f6060803d807600f653d803d951600f6310803d83ce00f6045803d835e00f6175803d906200f641e803d807a02d626b80b5840602d629680b582fa287a01ec0c1007b188401ec1e7007b2a2c01ec6e1007b07f401ec151065d003e007803d807629ea007ca8b001f00f4007c00f016b0c9c05ac29d016b06b405ac319016b09f405ac283016b121405ac411016b00ec05aca6f016b1f2c05ac4d5016b286405ac725016b2a2405ac58b016b1b5c05ac6df016b29e405ac55b016b154c05ac1db016b02d4061c2a70187137c061c38501872a44061c3d101870a5c061c08d01871b94061c093018712ac061c6b101871a4c061c04b01870b4c061c0a5018714fc061c2ad01870804061c453018702f4061c52101871544061c1c1023102d626980b585a202d654380b58a7a02d634b80b5952202d60e28582807b2a4401ec319007b121401ec03d016b104405ac03b14f500f6545803d801e00f6193803d863200f613e803d850e00f6141803d890a00f601d803d807a02d650c86d6807b29ec01ec5bf007b0e5401ec567007b29e401eca89007b02c401ec03d016b0a9c25e40b1854a02c61c280b4807b16fc01ec13d007b0b4c01ec03d016307e40e0403d8b7e00f61ca803d94f200f609e803d85a600f605e803d94f600f62b3803d951200f6398803d8dba00f60e0803d811a00f601e80b1952602c653180b1820602c63e580b185ee02c60e280b18b62030a01ec455007b060c01ec4b1007b0bdc01eca6f007b06743e5400f9516003e548800f864e003e0d6800f8632003e13e800f850e003e141800f890a003e058800f8dae003e370800f83fa003e17a800f94f2003e057800f8802003e196800f807a003e07e800f950e003e191800f8182003e29d800f8a5a003e0ec800f94de003e007832f8c420cbe349832f8c220cbe0d1832f90620cbe0ac8a96865b14f4196ca8706850bd62df84e283fb1a5c0fec1fd0d4102c653780b1952202c619380b1835a02c618c80b184fa02c614380b1850602c624280b1807602c653d80b1882202c626a80b18abe02c654480b18c4202c653c80b185ea02c619180b1852e02c637280b1895202c628480b187ce02c605f80b1838a02c62f680b1854e02c217ac03b05eb29ec17ac55f05eb29e417ac4d505eb2a2417ac55b05eb154c17ac69305eb1ac417ac1af05eb080417ac32d05eb0bd4197ca97065f01cc197c0c1065f14b4197c203065f05f451342f583b60bd63cd82f4865b157c196ca79065b156c196c553065b1564196c0c100e50c9e01f8a90838b16c40e2ca7d038b11ec0e2c47d038b12d40e2ca93038b12ec0e2c4bd038b02940e2c3f503890ab63ca82ad8f3a149a14eca91053b00ec14eca7b053b254c14ec485053b0a74156c59b14f10a7601d829d94f60a760d6829d86320a76143829d890a0a7626a829d855a) (ReplayFast.packedGroup 6 0x1b64c9806d83d601b653c806d8e6201b6124806d866e01b619a806d951601b61cb806d951201b606d806d818601b637b806d8f9601b628f806d834601b6023806d811a01b6039806d841e01b60ed806d811601b653e806d83ce01b63cb806d8cd601b61f8806d85f601b6549806d862e01b6004806d929201b6168806d874601b603682fe841f1bdc107c0db041f1f2c107c51f041f07ac107ca79041f1cc4107c249041f0e5c107ca89041f0494107c72f041f011c107c073041f076c107c08b041f1d04107c167041f287c107c2e10dbd059e10181678a5201aa061c9910187264c061c1eb018729e4061c73101870924061c39701872a24061c0db01870494061c1670187083c061c25501870ee4061c1db0187030c1d2ca1f074b25241d2c3f1074b01ac1d2c073074b022c1d2c529074b069410140c3898a030e14a80c3800e030e061835c841f1214107c255051d076e39781db861a076e34f81db8182076e1f381db85de2a1a0b3c99102cf264c0b3c73102cf09240b3c0db02cf04940b3c72902cf1cbc0b3c30d02cf29f40b3c16703b7287c0edc94903b71b4c0edc3f103b7076c107c26b041f0c8c107c145041f176423c41db8d82076e35e81db83ea076e36381db87721a7a0b3ca7d02cf26440b3c99302cf036c0b3c12502cf1cbc0b3ca0d02cf13140b3c29502cf001c0b3c54b02cf059c0edc5c303b70fc40edc28f03b70b24209416781b6059e09281678e52059e36081678d7a059e0fa81678316059e07e816781f21502092ca81024b1bdc1dd40c3841e030e54580c3824a030e061816789f6059e20e86b081c3106c2b740db81b6038654080e194de2a2a06dca9101b71cc406dc30d01b70eb406dc0db01c30f94070c1ad01c32a2c070c4ab01c30e64070c04701c3295c070ca8901c32a4c070c3fd01c313ac070c7530481036e39880db8e5e036e54880db861a036e0b380db94fa036e1cc80db83d6036e54480db94f2036e04680db874a036e54980db84c2036e32980db88ee036e1ad80db83b6036e2c180db8dd6036e06d80e181c20ebe08783af8d220eba1d2ca571515059e545816794ae059e549816794de059e39881678492059e3978167874a059e50981679322059e5488167861a059e1cc816783d6059e544816794f2059e0468167877e059e1db81678126059e1e581678d92059e0a581678eee059e12081679522059e046816780e6059e1af81678f82059e28a81678012059e0b383d1837e060a1e5ca8b0797295c1e5ca93079729bc1e5c2410797096c1e1c413051d0ede54883b783d60ede53c83b7811a0ede12483b787ce0ede2df83b7876e0f0e36483c388f20f0e00483c383060f0e0b083c3837e0f0e12081fe877f1cc41dfc399077f2a241dfca91077f07ac1dfca79077f02341dfca8b077f295c1dfca6f077f2a4c1dfc249077f1cbc1dfca13077f26441dfc30d077f17641dfc5bf077f0edc1dfc6c9077f11e41dfc009077f09041dfc0ed03050ede36f83af890a02da1d6ca6b15150ba617483ad8ec2104a1d5c32714f104965458125841e11c205bc24109b1028e05b80a3824a028a00fc01f0c19053e05b814e874b007c36e41d1816e074213fc01f04fd029e05b80a68523007c14843a38e8e028a12cc259014503be00f80ee836706cc05141938326028a0bac01f02e902e605b80b88743007c1e9439f8c5e028a15ac01f05690aee05b82ba812302dc0484301816e0c0204ac0b701290e6600f83dc80af015c0514397803e140a1cac01f0c1904a609480a2871f007c306438b8b76028a1c4c01f0e490e1e00f83ac8707007c1e9426b803e09aa101c2030145018603080a2870317cc0514379803e0f521b6c01f0a01062600f818886d317ac05140138026028a1b3c59b01450d9600f84ac86bb1d340514357803e1c921aac73901450d3e05b8398869b166c051434b803e0e82095c01f02550d2620880a28683135c051433f89aa028a19ec01f09110cee21f80a2866f156c05143358aa6028a197c01f0db90cb600f860e8653159c05143278abe028a18ec5a101450c662d780a285eb166405142eb8b22028a162c5ab01450b0e2ce80a2858316a4051429d8be2028a138c5e90145093600f86108493007c30641998146066654581998b4206662c8819988e20662121c323095107ae00f83e083971d9c0e5c76f0add063e00f818f8b82028a075c0a301d701fc075c56701d503d60d680f482af1394545414586460516186814587ca1b9209ac323026b0c3409ac18b0951043626f810d854e092206bc0d7150d032e01f81fe816f007c61d40a3803e29ea04ec053020101c612a80fc8077121401dc647007706b4060401f9516007e01d801f9502007e0a2801f803e01c652b8071952601c612d8348803f00ec00fc09d003f2a0400fc145003f0b0400fc289003f121400fc28d003f007c038c07101471314051c25501471e9c051c007014729f4051c0a3016f02dc065c1ad0197032c086c343021b2a24086ca87021b0cf43e040b7952202de01d80b7813a02de160829c8147191c00f407180e2028e0f58a26813b0274051c071014707ac051ca2701472a2c051c03b01472a04051ca5701472a4c051c25b0ed90276121809d803e0276323809d83d60276162809d890a027636b809d80e2027600b809d8e66)) (q (ReplayFast.packedGroup 6 0xf4548409d81a2027632e809d8a1a02761af809d870a0942034c3610139012e549804b88ee0992023c647067d00f6545803d94de00f201fc06f006500f601e803f8dee1f2a01ec03f007b00f4023c125048100fe242803f801e0eea01ec03f007b16fc01ec03d008f02a4023c1f9008f05b4023c065008f14dc023c04b008f2a24023c069008f2a1c0234069952601a654580698dee01a628f8069807e01a60458069835e01a603480b1864602c61bc80b18bb602c61b880b18dca02c632980b1866e02c619a80b18d3e02c61ec80b194fa02c622a80b18ab202c6461818080d31a4c034c54300d30c6c24c404b9516012e194804b808e012e543804b8116012e41a804b86f21a4a023c03f068500f637b803d8c8e00f601e80479512011e1948047856a011e36b80478696011e11f8a86807b2a2c01ec1eb007b29e401ec04b007b049401ec5bf007b147c01ec073007b023401ec08b007b00f4023c04700d30f94034c05100d3058c034c2f500d30c64034c0f500d3032c034c0dd00d31074034c06901632a4c058c49701631154058c3250a3900f60f5803d94f200f6039803d8a3e00f6323803d807a02c602580b1824a02c637b80b1857e02c650d80b18162033616c80cd92b21f02058c03f01631bdc058c5bf01630494058c7cb016314dc058c241016307e4058c04b016307ac058ca210163108c058ca79016328cc058ca890163022c039403d807e00f63c1803d8dee00f619f803d951200f6545803d8f9600f62df803d819a00f601e80b1952602c610b80b18a6e02c63cb80b183f202c605580b1855a02c60f580b194f202c605880db80e6036e07180db8116036e0e280db9176036e45980db85ee036e19d82aa819b00fc066c437019b07ac066ca79019b0584066c1bf019500f637b803d807e00f63c1803d869200f619f803d951200f63e5803d8b7e00f6066803d94fa00f62d8803d85f600f626f803d854e00f61c2803d81c200f601e80db81b603b608680ed852603b623980ed8a4203b60e080ed83d603b606580ed94f203b60b580ed823a03b603e81d481c32a2c070c6f701c31f2c070c79701c316c4070c03f01c31e0c070c3e701c30f8c070c3e501c30f64070c70301c32a1c070c69f01c31154070c09701c30024070c08b01c30fc4070c32501c30a4c070c95901c3171c070c7d50d59033623b80cd81b603361f180cd87b2033638180cd950e033622a80cd8962033206dc03f0955033606680db82f2022a061ca93018712d41da407f80962a4203dc04b1521015e193805794f2015e057805782c6015a038ca7d00e30e2c2b7404b8e62012e025832e80db12ec036c0ed05cd012e0f5804b94f2012e398804b872e012e544804b81b6012e092804b8e52012e397804b861a012e4c9804b9322012e036804b941e012e127804b8186012e025807180e201ee0fa807b84b601ee549807b81c201ee0c5807b826a01ee2a0807b8e4201ee1ac807b816201ee001807b855a0b4a038c72f00e31cc4038c0db00e307ac038ca7900e3264c038c99100e301b4038c0c300e3012c038c07100f7049403dc24f00f7092403dc07f00f72a2c03dc39700f72a2403dc30d00f716fc03dc07b02070c8c081c13502070abc081c12302070534081c1df020706fc081c2bd02072a1c081c08b020721fc081c28502070f241f8407b81b601ee092807b80da01ee127807b8e6201ee0f5807b94f201ee4c9807b818601ee038807b849201ee19b807b866a01ee358807b8d2601ee0d2807b840201ee03d8103851e040e1dc8103890a040e2ac81da80f7036c03dc69300f71ac403dc20100f7069403dc73100f707ac03dca7900f7264c03dc06d00f7030c03dc07100f7092403dc33700f70cd403dc6f700f7156403dc04703b5012e50c804b824a012e127804b872e012e544804b861a012e12a804b836e012e058804b853e012e0a6804b85ee012e1cf804b861e012e082804b8216012e091804b89a2012e2f2804b8646012e025807b820601ee209807a80e30494038c24f00e30e5c038ca8900e30c34038ca7d00e30954038c1b700e301c40d1c1a303cf2a4c0f3c1e7041f0c8c107c123029b16fc0a6c0b1029b07fc0a6c369029b05ac0a6c1610299079e53e81e7836e079e39081e78162079e05581e78006079e1cd82f6834729f40d1c653034711dc0d1c0e70439030e03680c39432030e06d80c3824a030e12780c3941e030e4c980c38e62030e39780c3861a030e1c180c38346030e53e80c383ce030e54980c38186083e130820f8ca6083e1ad820f89661baa0f3c27103cf0ba40f3c72103cf0c8c0f3c65304bd068e4c981a38e62068e1c181a384e2068e03681a3941e068e54581a38346079e54981e78f46079e4d683148347036c0d1c2fb034701b40d1ca19034704940d1c24f034726440d1c72f0347068c0f3c16903cf09840f3c47703cf12140f3c41303cf0ee40f3c58303cf1acc23c41a381b6068e17d81a39326068e39881a38706068e03681a39432068e09281a3849e068e12481a3866e068e39481a38e5e068e0d181e7826a079e13381e78ade079e12d81e78ec20f0a0d1ca8b034709ac0d1c6b1034722e40d1c26d03470d5435e406d81b601b6092806d80da0902061ca9301872a2c061c4fb0187194c061c8bf01870c8c358406d9322) (ReplayFast.packedGroup 6 0xafc082ca91020b00f4082ca81020b03a4082c1ad020b1214082c423020b2a2c082c1050233223c08cc38902330c7408cc0ef0233196408cc33702331b5408cc10b023329f408cc24102a1042e313810b827e042e358810b8d26042e218810b8402042e42685dc820b2a44082c03d020b0c4c09641038c8e040e19d838c81eb2a4407ac03d01eb2a0407ac1ad01eb121407ac42301eb2a2407aca2101eb0c4c07aca1b01eb0afc07ac95901eb040c07ac28101eb001c07ac3f901eb0d5c07aca7901eb01cc07ac08b01eb09e407ac0f5020b0fc4082c5b5020b086433041039522040e01e81039502040e15f81039436040e18981039442040e0d68103890a040e21181039512040e4ac8103807a040e5408103825a040e12081038bae040e25b810387f2040e146810394fa040e54981038842040e2da81038332040e36a801e81f70c9c07dc64901f704ac07dc7750dc103d654580f5943603d601e80f5950203d653e80f580d603d612080f584aa03d645d80f5833203d61ae832e81d3254c50d40d38b46034e0698a7c81ab121406ac1490dad02d6074819a812702c4540408d9812053a030c3290499015601f805594fa01560498055952201561f380559516015603080558cc601560468055895601562c1805580aa02d601e80b5950202d611780b5843e0352046c093011b2a44046c03f011b29f4046c477011b2a4c046c0b5011b254c046c95d011b2a24046c3ff011b19fc046ca8b011b295c046c3bb011b08bc046c061011b0c1c046c3e7011b03d4046c313011b1d54046c03d011b0904046c1b7011b001c046c23d011b0e24046ca79011b023407dc11901f70ccc07dc45301f72a1c07dc895010503d605a80f58cfe03d654580f594ae03d61dd80f5952203d601f80f58cf603d634180f58d0e03d62ec80f584ee03d619380f594f203d619180f592ba03d654480f594ae03d635880f580e603d64628166816b19fc05ac1b100c32a44030c09300c300fc030ca7d00c32a2c030c2b900c30f9c030c6fd00c30154030c2b300c3160c030c47700c302d4549405594fa015654880559436015650e80558d7e015652b8055898a015654080559526015612a805588ee01562558055878a015620b805581aa01560ad805582fe015201fc093007f0ae401fc65f007f1bf401fc03f00c32a44030c67f00c319ec030c68300c31a1c030c3e700c3287c030c56500c30bbc030c17d150d00fe548803f807a00fe6d7803f807e01863438061996a01862ae80618656018603080f5812a03d665380f5997a03d666e80f586ee03d62c280f5857203d604980f58cbe03d637e80f58cd603d633280f59e6e03d679280f58cfe03d633d80f58d0603d654580f59d5603d652b80f594d603d654980f5813603d607a80fb86c203ee54380fb9bee03ee49280fb8cd203ee38e80fb82fa03ee66b80fb943a03ee1ba80fb80fe03ee2c180fb9a9203ee69b80fb88ee03ee6a180fb9a9e03ee30380fb8bfa03ee1d480fb874e03ee00580fb863e03ee31b80fb99ca03ee19f80fb84ee03ee36f80fb8dde03ee71280fb866a03ee19b80fb859a03ee6bc80fb8b9a084a07ac09301eb1a1c07ac67f01eb2a4407ac2b901eb197c07ac6fd01eb19ec07ac68301eb176407aca1d01eb0cfc07aca8901eb0d9c07ac17d06a1038e19f8a88807f024c01fc65f007f0ae401fc03f01c71bf4071ca9101c70f9c071c07b01c70bbc071ca8701c72a2c071c925016b295c176407b861a02d201fc67b007f19fc01fc093007f0ae401fc65f007f1bf401fc683007f1a1c01fca93007f00fc03dc07b01c70cfc544407b858601ee53c807b802e01ee056807b952201ee071807b924a01ee313807b801201ee046807b82fa01ee07a807b943a01ee0b0807b861a088201fc67b007f19fc01fca91007f024c01fc2b9007f197c01fc6fd007f1a0c01fc687007f0e6401fc357007f16fc01fca89007f29e401fc0e3007f249401fc627007f002401fc08d007f03d401fc161007f05f401fca1d007f0c3401fc07b007f176401fc1f7007f03ec01f40f5830603d618680f583ba287205dca7901772a4405dc0eb01770d8405dc1610175038e0398a90816b159405acb311439024e04980b5924a02d654880b5950e02d622d834281272a44049c0e301270ae4049c67f012719ec049c3e70127116c049c093016b12ac05ac477016b29f405ac65f016b02d407ac34901eb0ca407aca8901eb1bf4076c0b101db2a04076c25b01db02c4076ca8101db1bbc076c6df01db1794076c24501db12d4076c5210219038e54880e388b6038e05880e39502038e12780e39522038e1f380e381c603b619380ed94f203b654980ed857203b633f80ed8cf603b611280ed85de03b654380ed815e03b619480ed951203b619380ed94f203b654880ed811a03b605880ed950203b654580ed84b203b637280ed864603b625580ed866e03b619a80ed810603b626480ed88a603b641880ed824e03b652b80ed8d6203b646280ed8ab203b60b380ed94fa03b61d8806c814b0b4c052c0a50f71038e33f80e38cf6038e34180e38d0e07f2070ca8b01c31994070c55901c306a434440b7816e2a0206dca8901b7074c06dc64701b70ca416540d19d36034674c80d18726034654580d18f0a2a4a066c52d0d31032e324811a8163)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae020806b8c8e01ae0358079824a01e612a8079808201e6323807980ce01e60358079801e01e60118079952201e6092807985aa01e61ff807980f202360a2829a80f3010403cc64700f3019c03cc06b00f3003c03cc02300f32a4403cc00500f30a7403cc01300f300c403cca7900f30c3403cc29f00f301ec03cc20900f3084403cc079011b0f9c0ce407b880201ee333807b8a1e14ba03cc04100f309f403cc6470d2d01ae537806b94ae01ae540806b952601ae027806b84c201ae0c0828a80cf0104033c00f00cf0a74033c01300cf2a44033c03100cf29e4033c00500cf0354033ca8900cf0274033c50900cf0d64033c35f00cf0b4c033c66700cf1434033c10700cf0144033c14900732a0401cc2450bad00c6160809e8027005c197400f9522003e020800f80ce003e0078013802600c60b3803180fe01a2009c0b11501003e020800f80ce003e01c800f80f6003e4c8800f825a003e186800f8126003e00780139b5e004e24280139af2004e06a80138422004e104801382ae004e08b8013800a004e54580139d56004e03c80138c8e004e0d68013996a004e672801380d6004e027801394ae004e0be80138b16004e0098031952600c653c803188ee00c61ad8031898200c63298031827200c62c1803187b200c62228031888200c63818031950e00c61be80318a0a00c600e8031879a00c6018808c80d70104035c07900d7019c035ca1f00d70354035ca8900d70844035c20900d707ac035c06b034d01e650a8079896a01e603c8a9280f7024c03dc06900f712d403dca9300f72a2c03dca5700f3082403cc21100f31c8403cc39d02b901ae4a4806b92b201ae1ce806b8f8201aa01cc041007307ac01cc0670073024c01cc255007329e401cca8b007300e403cc06900f30c3403cc65700f3082403cc21100f3295c03cc0d500f32a2403cc39d00e501a608d80228073024c01cc2550073091401cc06900732a4c01cc0c30073195c01cc4770073109c01cc45700730bcc01cc1c7007101a652b806981aa01a65448069841201a61088069873a01ca033c04100cf0354033ca8900cf0014033c29500cf09e4033c06700d307ac034c32f00d329e4034c0ad00d3005c034c09d00d301a403cca8700f3282c045406780ce01e654080798dee01e6545807994de0eea033c9e900cf2a4c033c4c500cf019c03cc3b500f311dc03cc27900f32a2c03cc4ab00f301e403dca6f00f710e41814079804601e62a0807986461ac2033c9e900cf1314033c3b500cf13ec033ca9300cf01ec020403981fa00e611e8039847600e603c803980ce00e601c8099844602660a3857480f709bc03dc47700f707b403dc1e300f7117c03dc45d00f708f403dc09904750106058804195020106548804182a201060958041815601060dd804182fe0106120804184aa01060b18041861a010622e804180f60106020819b898a0472020ca93008311dc020c23d008301041da41639502058e13981638756058a0bfc12b02ff02ac0bfc1bb02ff02c40bfca8102ff05440bfc9f102ff04740bfc30d02ff0a740bfc17f048104ae058812b952204ae22f812b8256066e53c819b864e058e54081638482058e2bd8163815a0922095ca910257117c095c0b102572a0413940ab816202ae54080ab800a02ae16980ab825602ae53c80ab81560952095c0b102572a04095c15102570c9c095c241025704ac0b1c24902c70a540b1c0ad02c7058c08e40ab952202ae23e80ab82a202ae05880ab950202ae0cd80ab848202ae0db80ab84e602ae18680ab88ba02ae03d80ab823a02ae26280ab847a02ae11d80ab89f602ae1da8099813202aa0cdc151033702c40cdca81033727c40cdc11d03370c34139419987b206661e7819985ce0666549819988ee066613086a482a32a440a8c45b02a302c40a8ca8102a3093c0a8c151033315ec0ccca79033302b40ccc32704910606058818188262a020bfc1f902ff07ec0bfc0ad02ff2aac0bfc3ab0659027e193809e82fb3cdc0beca6b02fb295c15141678162059e12a8167848a0a3a04fc29d0659014e029809f813e0a820b1c30d0af503560db80d58162035654080d58482035618180d592ba035619480d581aa0e620a8c45b04e5053606382d28293191c0a4c6f7021504fe22d8a90826b0c8c372412f950204be1228298825b01fc69b411d8046046e0278a1c80f70c3403dc07b0237013c011411994ae287a085c6a1021701542b9410580aa1a8207accbd19b903be4aa83b281d31214074c6f707bd010602080ab80ce088a01fc615007f18dc01fc12f1bdd00f62f6803d880200f601f86a08047286c011c42300472a24011c03d004702ac011ca9100470ffc011c9530047008c074ca8701d32524074c95901d302c4074c31301d30904074c28f01d3001c074c3eb01d303a4077c53d01df0c14077c701089503a618d80e9862203a654580e9950e03a644a8692815702c4540403d951600f607a803d943600f6082803d862600f6548803d807a02ae54080ab850202ae00380ab81de02ae36a80ab866e02ae18e80ab865e02ae1ab80ab84f602ae4ac80ab857e02ae51080ab861202ae07480ab835a02ae24280ab884602ae44780ab8cb202ae08580ab94fa02ae03580ab93d602ae0db80ab81560bda082c0f5020b286c082c959020b) (ReplayFast.packedGroup 6 0x64c02fc1b300bf0ca402fc19f00d9004e0298013861a004e00f80138262004e3af8013894a004e0c580138046004e52b80139526004e0ae801394fa004e0348013809e004e0cd80138586004e53c8013863a004e056801382be004e4f780138396004e126801380c2004e54480138622004e009805f81ae017e05d805f80be059e20381b48263007c098c05302630c34098c02302632a2c098ca5702632a4c098c38f02631d7c098c39702630d5c098c19b02632a24098ca7902630c44098c0af026302ec098c4070263105c22940e9823603a60f480e984020262058cccd016318ac23540718eea0932029c14500a71d7c3724039890a00e629e8104803f069c00fc167003f04fc00fc039003f29f400fca8b003f0d0c00fca87003f225400fc53d003f014c00fc131003f085c00fc737003f041400fc4a9003f121400fc0e9003f062c00fc0a3003f02c400fc0f3003f07d400fca93003f07e400fc4c9003f070c00fc831003f15bc00fc071003f174400f41679516059e0d38167802e059e09f81678686059e5438167871e059e29e8167912a059e06c81678bc2059e24281678dea059e0b3821d8162087653e821d952608761c5821d9062132201cc053007315ec01cc0f30071044637281118246044210dc15d0437071c10e4219881e08660398a88842702bc109c0c30427014c109c4bd04270144109c12304270524109c175052501ce1098073950e01ce194807392ba01ce545807380e60866549821994ae0866141821986f2022a10bc53d042f03e410bc0e90209084e09f834280e702c4039c48500e704fc039c32900e7014c039c39900e7151c36b406980d201ca02ec05d00e508460348072823b0474039412f897e01ca074c0e900e502c6058812e82cf059c0394039816200e205bc0b1016d083e7928246814702c4147407980f2028a0a7c079029d082e14b8072841309cc039420584b601ca03bc0b100ed05a60588168826304c4039409b9e4a026a100c0790b9d07f62bb8072809f013c03941fb816212da0fbc61700e507d60fa8072800f02c400341ed84aa01ca0f3cf250c59077e058830283bb12fc0394037816200da0edc25b00e506ae0d58072828f051c0394141828201ca0eac24100e5074e12a8072839b09ec03941c784c201ca0e2c0b1051d07060588288837702c414641ad835a01ca0b8c32902e305c40ddc67d037719e436b4105820a1a5a0d8ca8b036313e414141af864606be0a281af85062a1a0d4c2ef03531b940d4ca8703530c8c14141a78162069e03981a780a6069e0d381a9952606a612d8752834f01cc0d3c1a703532a2c0d4c14503532a1c0d4c323035306b40d4c14d0353133c26441a7827e0dc20d2c073034b090414341a381860b9a0cec45f1521066e22e8a90833311cc548417f88ea2a420bac3591521058e24a8a9082bb11dc5484151879e2a420a6c3e5152105261af8a90828b0d84548413987b22a42036c4c502e9012e0258a9080a3014c036403d80a200f2061c0ed018502ae07680aa825b182c5484093870a024a095c0ed0e1d03ae19380ea81bf3c9406f400b80f2002e1d4800a812b0dec04a41258a2e0252035c07900d5047e03c8556823701e4102411980f21caa077ca6b004503b6127807281b70ca407740cd8cd60332067c0c9019f0bf4067c0cf09fd00ee058803b80e600ee323803b825e00ee242803b8076036e02a80db81b603b61a480ed8cda03b602e80ec822f131450f410b80e6042e12d810b8986042e08f8238811f0c9c04740fd8c8e03f606c80fd8d3603f637c855881eb0e4427b40d98c8e042a06ac0790a0d030e0b5846481570584055c1b90e1d0156039805580aa00ea04fc21b1521027614f809d8f3e053204cc0d105b5024e23382b6811b29ac513407b81b20b4a03cc0b11b5d01ce0588a8080d70e9c18f406789d2019e31180679a8e019e30180678c0e019e6a880679a86019e2ae80678b02019e65380f48057014c1564029805600a601482f880bb121402ec1ad00bb256402ec94908f1015e4c780578faa1962029c24500a702c45404041864e0e1a009c3290027015c544400f801e004e0588a80801f003c009c01300830c34020c6af008327c40344013801e004e02080138026014e4f8805380fe01a2018ca8b0063295c02940139522004e033801388ee004e0078013802600c6255803181aa00c6544803184c200c60208031951600c6018805d84160176104805d87420176056805d89520176073805d81ee017614f805d800a01761af805d85a6017600c805d84ae0176543805d8332017652b8052803329e400cc1cd0033006402ec22300bb01740194067801e019e54980679522019e020806781aa019e54480679516019e018806794f2019e039806794ae014e10480538422014e1a98a8a80272a2c009c00f00270a74009c04100270014009c01300a700c4029ca7900a7014c033ca8700cf0104033c64700cf003c033c29d00cf004c033c03100cf29e4033c00500cf019c035c9f100d701ac03cc6ab00f31acc03cc66900f301e403dc06900f70c3403dc99100f72a4403dc29f00f701ec046c08d01270464049ca930127194c049c261012711dc049c2df01270d7c049c27d01271fb4049c69d01270d1411b408d8da20cf203cca8100f31bdc03cca6f0775)) (q (ReplayFast.packedGroup 6 0x2b608880ad85ce02b619180ad82a202b626784c8813b12c40c1407783aa01de2428077838a08a201cca7d0073071c01c406386862a1a00cc0bf0201003e00c800f8686003e0078a8680330064031ca9300c70c34031c13f0025003e6a7800f83aa003e00780638af6018e0ea8063801e018e0318077890a01de3c18077803201de549807780e201de0568077815e01de047807794f201de29a80778d2e01de2ed807790061322031cd4f00c73544031c1c100c70714031c21500c7081c031c4a900c703c40fc400f9a9e003e0078063890a077a007cd4f001f0064007ca93001f01fc007c071001f0754007c783001f3544007ca8b001f003c031c10500c70304031c73b00c71d2c031c74900c71ccc031c33b00c722ec031c87f00c71a9c031c7fb099100666a7801980c6006600c8a8680c7057412b401983aa00666a78019801200660e3801982d200660ae80198032018e0db80638196018e0ad806380c601de04e8077861a01de03b80bb823a02ee00980bb809e02ee26280bb878a02ee0c080bb847a02ee20f807c80c70754031c5bf00c704fc031c1fd00c704ac031c24300c7018c020401983aa00666a78019838e00660b48019890a00660ae801980e200662df8019803202ee09f80bb8f0602ee25580bb848602ee1f380bb8d2e02ee29a80bb94f202ee0558041827e01062558041951601060ad8041887201060c1804182120106258804182f2010652b86b08033002400cc1d50033353c00cc1c7003316fc00cc1bb003305a400cc4850033057400cc0c70033056c00cc09d00330c3400cc0770033010400cc11d0033004c00cc04f00330c2c00cc4c5003303ec00cc05f0033012c00cc3c100330f1400cc2f3003329e400cca89003303dc00cc0e7003310f400cc43500330064178409d83aa02766a7809d82d20276242809d838e02760ae809d80e202763c1809d8956027619f809d87ce027621c809d888a0276220809d8d2e027629a809d94f2027605d809d813a032603f80c9823a032600980c9898a07da05dc0cf0177032405dc0e509fd01060ea80419a9e01060e38041808202ee53c80bb8b7e02ee0b480bb801e02ee6a880bb823a02ee00980bb898a02ee08181bc814f2494053c64b068d023e53c808f8c92023a051c0b50b8d01ee092807b8aba01ee653807b997a01ee66b807b8e3201ee69f807b8bee01ee15d807b830a353a01cca7d0073031c01cc15d00f5007e09f801f81da007e169801f893e02f2009c02300272cc410840098012004e53e801383aa004e00f8013802600e60dd8039838a00e61ab80398072028e05180a78046029e50e80a7898a029e59880a79526029e0ae80a781f20992051ca7901470024051ca7d01470c34051c07f041100e600f803986ae00e653c8039801200e653e8039809e00e60118039861a00e603f820880270024009ca7d03a50026004801380262a1a004c1d50013007c004c071001314f4004c0390013028c004c64900130594004c7830013032c004c647001329e4004c009014f066c053c1e1014f06fc053c2e7014f2a2c036c02300db295c036c06900db2a4c036c4c500db066403640a3861a1e0a01cc01f0073028c01cc023007301c401cc039014f2a2c053ca57014f2a4c05b40a383aa028e03880a38072028e0e280a383ea028e0e080a38a7a028e18680a380fe028e38a80a381f2028e07980a39516028e03a80a38952028e0fc80a3877a028e44a80a38d36028e0c580a3841a028e0e180a380ca028e33580a38ade028e08880a38ba2028e13f80a38b72028e2db80a3872a028e00480a382aa028e0bd80a387e2028e4c780e0810304e4040c40d049501c60388081827e02061868081951602060118081835a020652b8081952602da038c1d500e32a2c038c1ad00e30534038c37100e30704038c36300e303e4038c07101030204051ca93016d0206264808194ae020618d8081827602060038081898a287a038c07101030d0c040ca87010306b4040c1c101030dc4040c0f1010303dc040c14d01030d8c040c0a30103133c040c081014f13245494081829a02062558081833202062758081846a020622880818bc6020638d8081826e0652038c12100e32a1c038c64100e305341b1405380fa042a009c01f0027014c009c30d0027004c038c0ef151500b6315802d805a01c66a38071804a01c6092807180ce01c60058071816601c6180807189d201c666d80718b0201c66a18071814e01c60358071807e01c60a7807181aa01c600880719c1e01c61718e0c80270514009406d952601b60ea806d83b601b60cb82f28027004c545405f8652017e50e801780e20202009c75f002704c4009c01700271294009cd3700270094009c0530027066c009c19d00270bac009c31d0027055c009c2c3002729e4009c0ad0027007c009c30d0027008c009ca57002705f4009ca9300270134009c15d002705fc009ca7d0027353c009c2a900271574009c125002708b4009cca700273394009c0690027188c009cd470027180c009c00b0027004c02fcd7900bf075402fc0b700bf05bc02fc11f00bf065c02fc48500bf06b402fccdb00bf00fc02fc2e700bf32d402fc58100bf32f402fcd4300bf335c02fc5fd00bf3aac02fc71900bf046402fcd3f00bf17dc02fc25d00bf080402fc17700bf) (ReplayFast.packedGroup 6 0x2a4c00fca8b003f000c00fc063003f075400fc071003f24ac00fc83b003f298400fc7db003f007c016ca79005b02bc016c1f3005b05b4016c6fb005b1a5c016c53b005b14b4016c113005b254c016c6df005b0cd4016c97f005b0794016c1d7152d007e031801f83aa007e038801f8f06007e37d84a6802b027c00ac09d002b12cc00ac0650321001e001800783aa001e0048007803e001e53c8007815e001e0fc8007802a001e545800783b6001e549800794ae001e0038228802b007c00aca79002b000c00ac1d5002b002400ac0af002b07cc00ac16b002b058400ac16d002b071400ac1bb002b121400ac141002b051c00ac33f002b2a2c00aca89002b06ac00ac02d002b162c00ac181002b00cc00aca57002b2a4c00ac09f002b115400ac183002b101c00ac19f002b130400ac4f7002b100c00ac2d7002b021400ac2dd002b029400aca95002b052400ac2a5002b012400ac101002b005401a402d83aa00b60e2802d80c600b6004802d800600b600f802d94f200b60dd802d951600b60d5802d815e00b60f9802d82d600b60b0802d87e600b60b6802d890a00b619f802d9c4a00b6755802d828e00b60a0802d99ca00b60fc802d9e6e00b669b802d981200b6038802d996a00b61ff802d809e00b64ac802d92a600b6003802d84c600b677e802d806e00b6549802d84a600b6041802d8f0a00b6018802d83ce00b6173802d864200b6016803994fa0822016c233005b08c4016c4c7005b35e4016cc21005b09d4016c07b005900de001803783aa00de0048037803e00de53c8037815e00de0f9803782c200de0b58037809e00de00380378306130200fc063003f075400fc009003f01c400fc535003f1e0c00fc327003f044c00fca8b003f007c01bc1c5006f121401bc365006f092401bc189006f0ffc01bc04f006f0b1401bc007006f022c01bc379006f037401bc693006f2a4c01bc31b006f1a5c01bc3e7006f05cc255401f8012007e0ea801f9516007e001801f8b7e007e0fc801f803e00de019803794ae00de54982048067045c003401f809e007e00382288007000c00fc1eb14f1000e03f80038006007e00f8033898a01a200fc07f003f008c00fc04f003f2a2c00fc069003f075400fc783003f295c00fc063003f01c400fc01f00671214019c1dd006707dc019c18100670cd4019c337006729f4019c2c900671f04019c05500670364019c34700671a54019c49d00670334019c80700672014019c6bb006709e4019c31700670b94019c33b00671c2c399401f80fe007e011801f9516007e52b801f952602da001c01f00072a2c001c07f0007018c001c1d5000700dc001c033000724ac001c83b00071bec001c349000729ac001c95300070234001c66f00070ac4001c2b50007022c001ca3100070b1c001ca8900072a4c001c0030073027c0864033806e00ce0198039952600e600f803980fe00e6031803983aa00e60388039807200ee242803b808e00ee544803b869200ee040803b951600ee52b803b806200ee045803b917600ee19d803b865e00ee01d804383421cca01dca8b0077295c01dc08b007722ec01dc18f00770cd401dc03100770cec01dc8c5007714a401dc485007713e401dc4e70077037401dc6590077015c01dc8030077201401dc0fd00771a7401dca7d0077080c01dc29f00771b7c01dc20b0077120401dc10d0077052c01dc1cd0a4100e601b8039806600e6549803980c600e601c803b881e00ee12c803b852200ee544803b831206c201cc037007300cc01cca9300732a2c01cc1d5007302fc01cc01f007302bc01cc07f0073018c01cc4df0073295c01cc0310073022c01cc2b5007322ec01cca8900730cec01cc32f007304a401cc7330073070c01cc1a1007304ac01cc4f90073037401cc7350073058401cc6590073045401cc0b505f100de057803783aa0cc2019c033006f2a240394033813e00ce00f8033815e00ce0ea8033881e00ce040803389be00ce0868033817a00ce22a803383d600ce0198037864600de2078037816e00de0ed8037806e00e60d58039808200e60a0803981ee00e60b18039801a114a019c009006702bc019c1d50067027c019c01f0067103c019c10d006701c4019c2a7006700e4019c063006707ac019c075006702dc019c03b00671214019c05d0067171c019c03d0067162c019c0b50067010c080401f80c6007e0ea801f80e2007e3c1801f80ee007e019801f813e007e259801f8072007e082801f8182007e0b8801f9512007e040801f813a007e00f80518292024a019c0af00672a2c019c06300672a4c019c03300a320ec028c0db00a32a24028c4c900a30c8c028c12300a302040284033952600ce05d8033897600ce0ea8033815e00ce0ff803380ee00ce3c18033869200ce031803380e200ce0f58033817e00ce041803385ce00ce055803380de00ce53e8033807a00ce0828033818200ce01980c782e22a22041c1510107048c041c4ab01070c8c041c1270107020c22940bf827202fe04080bf83522a2205dc0770177075405dc78301770d2405dca930177058405dc16b017712ec05dc11101770b9c05dc3230177054405dc4ab0177049c05dc45301770c6c2644077815e01de0318077890a01de03b80bb825602ee0b080bb82d602ee04e80bb952602ee25d80ad9516))) (q (q (ReplayFast.packedGroup 6 0x360cb800d80da003604b800d80fa0036169800d830200360b680a0800f001c006c003001b04fc006c30d001b008c006c04f001b0474006c19b001b0754006c017001b16fc006ca8b001b0c9c006ca79001b065c006c06d05cd001e0018007827e001e18680078026001e5498007816e001e69b800780e2001e65a80078012001e60480078006001e0ce8007801e001e1868007827e001e08e80078026001e26280079526001e0118007809e001e0cd800783aa001e242800786ce001e53c8007815e001e003800d94fa00362ae800d83b60036672800d818a003604a800d87020036059800d8caa00360e8800d89d2003666d800d8b0200366a1800d8bfa003608d800d812200360f4800d840200360e4800d821e0036033800d80d600360a9800d8c4600366a3800d804a0036005800d807e0036011800d809e003679b800d812e00363bf800d80be0036169800d95120036712800d803600363d0800d80f2003602c820e800f1314003c1ed0379000e0ea80038006001e006800794fa001e14f8007800e005624f857a800f0034003ca7d000f074c003c019000f0034003ca7d000f04b4003c007002b000c00ac063002b075400ac1c5002b121400aca8b002b1e0c00ac015003f295c00fc5bf003f022c00fc1f9003f22ec00fc36d003f06e400fc1a314f10066006801994fa0066003801983aa00665498019838e00660b480198966195a006c063001b003400cc1d50033007c00cc1c50033111c00cc1350c810036014800d94f20036038800d801200360ea800d8006003600f800d838a0036010800d83e600360b6800d83f20036032800d890a0036003800d801a00661de8019822200662008019803200ae080802b808a00ae00a802b85a600ae049802b867e2a2200ac143002b0cfc544400d83aa0036001800d803e0036010800d80520036003800d829200360ba800d801a00565498015835e00560158a88801b0754006c1bb001b03dc006c175001b0524006c323001b29e4006c007001b0714006c485001b000c006c1f3001b05b4006c033001b06ac006c0c3001b07e4006c065001b0504006c041001b0054006c455001b058c006c453001b038c006c4df001b0034086402980e200a60ea802980c600a60018029803e00a60e28029804200a60f9802982da00a62428029800e00a629a8029864e00a61de80298d2e00a60a4802982ea00a64928029923600a6014802d952600b60d7802d951200ae015829280530754014c1c500531214014c00300530934014c6e100531054014c5e50053042c149402183aa008600f8021838a0086242802183760086031802180e20086057802181e2008653c802180ea008629a80218f061a5a00fc003003f075400fc01f004316fc0fc401f800e007e10c801f8006007e69b801f80e2007e65a801f8aba007e195801f83b6007e549801f803e00860148021890a008667280218c4600866a38021804a008600780218c0600860058021951600860ea80219dfa00863c2802184a600867558021800e008603180218012008660480218106008652b8021806200862df802181520086045802180ca008645d802186da008653c8021818600860568021816200861f9802199b600862c080219a8600862fe802180d6008601f8021834a0086109802180e600861158021844e008626f80219512008671280219af20086610802186fe00863d08021821a008608c802180f6008613a8021803200860a9802184ba008606a8021804200b670d802d840200b6190802d86d600b6285802d9bda00b606f802d80f203fa014c1db00532a4c014ca8b0053295c014c1d500531e0c014c1db00532a2c014c0070053018c014c071005300b4014c31b005320d4014c555005300dc014c0350053000c014c1d500530024014c0710053018c014c1db0053007c014c783005300b4014c00700532a2c014c555005300dc014c0af005307cc014c0650053030c014c83500532a24014c31b00532a4c014c1cd005302b4014c1cf00530454014c14300530e14014c029007300640524035801200d60578035951200d60ea80358f0600d6003803580c600d60388035827a00d601a80398d2e00e620080398b8a00e60838039829200e60228039867200e6342810c806b01d401ac149006900de5458037964600de549803794f200de29a8037864e00de34b8037900600de0478037831a00de1628720805b076c016ca93005b07d4016c063005b00b401bc5db099100d60ea80358f0600d60038035800600d61148035867e00d65448035854e0292019c3ff006d00b6549802d8fb600b6004802d83aa00b63c1802d800e00b6031802d80e200b634b802d8a6a00b629d802d8a5a00b6200802d94f200b6057802d8a5200b60168033806600d600c8035806a00de12c86d6806b075401ac003006b1e0c01ac007006b1b5c01ac329006b2a2401ac1a5006b084c086401982ea006600c84a880672a4c019c00700672844019c2cf006712a4019c323099100b6004802d815e00b6003802d800600b60ea802d805a00ce1ff8033806600d61948035951200d60d28035842600d608680358d2600d60ba80358032090a019c1d500671e0c019c6e100670794019ca9700670564126402d83aa00b63c1802d8dae00b61a0802d83ca1b7a00fc1db003f) (ReplayFast.packedGroup 5 0x5e0018017861a005e09f8017823a005e26280178026005e0cd8017801e005e0d58017839a005e0088017804e005e04880178ad6005e38c80179a8a005e2fe80178232005e08d80179af2005e2fb8017802a005e69b8d3e800b000c002c30d000b04fc002c11d000b1314002c013000b066c002c1d5000b29f4002c1c7000b05a4002c15d000b012c002c2f3000b0f14002c0e7000b043c0ec4001801200060fd80019d5600060a38001828200060018001861a000609f80018026000679b8001801a000604d800180e2000665a8001800e00060c38001824a0006274800199ca000631180018b0a000608e8001898a00060118001809e00060cd8001801e000660480018aba00066538001997a000666e80018b0200066a480018c0600060058001800200166bc80058caa001602f800583b6001605b8005817200160d5800580d6001600a80058022001601f80058132001669b8005804e0016100800580f6001604881e8800301c4000ccb50003001c000c18700030494000c4e900033394000c62300031574000cca7000332f4000ccdd00031604000cd4900031614000c00f0003180c000c00b00032a1c000c009000307ec000ceab0003051c000c1410003000c000c30d000304fc000c01300033cdc000c00d0003026c000c2690003079c000c11d00031314000c0230003013c000c0d100030224000c08700030014000c19b00030674000cc090003047c000c03f0003076c000c0b700031214000c1ab00030044000c02700030244000c001002f15ac00bc373002f080400bc25d002f17dc00bcd41002f0dbc00bc57d002f0d3c00bc37d002f029c069400182a6000600080178c72005e02d8017867e005e0c9801785920f1a008c01d0023004400bc45501e90036001800d827e0036186800d81de2a2a003c003000f001c006c13f001b0c34006c023001b2a2c006ca57001b2a4c006c00d002f076c00ac003002b04fc00ac30d002b008c00ac1d5002b071400ac647002b047400ac04f002b06043bc400d83aa0036001800d861a003609f800d800e0036545800d833a00360f1800d8046003652b800d95260036006801583d6005653c801583e200560f78015833600560ed8015816e005624280158c8e005608e8015809e005602380158dbe005601e8015898a005609780158b1600565448015826600560758015805e00560a5801581462a1a006ca7d001b197410d40078006001e09f8007861a001e01180078336001e0ce800783aa001e0098007823a001e02780079526001e2628007800e00360ed800d816e0036545800d82660036242800d8b7e00361b3800d94f2)) (q (ReplayFast.packedGroup 4 0xc000c13f00030c34000c0230003013c000c001000b0d34002c485016d00060018001861a000609f80018026000679b8001801a000604d800180e2000665a8001800e00060c38001824a0006274800199ca000631180018b0a000608e8001898a00060448001810e00060cd8001833a0006007800183aa00060fd8001828200060a380019d56000600280018aba00066538001997a000666e80018b0200066a480018c0600060058001802e00060008009828a00260268009816e00262428009835600260e68009802200260138009812200262b580098e3200266a280098bfa00260358009807e002600480159af200560b780158afa00561b780159a8200562fb801584ba005610080158c7200560c9801580a60182004c071001332d4004c0070013061c004c125001313a4004cce50013188c004c55d0013329c004ccbd00133374004c58100133524004c5850013003c004c6030013002c004c56b00131c64004cd45001317f4004c06b001300fc004c003001304fc004c30d0013008c004c04f0013002400acc09002b195400ac05f002b005400ccd37003301ec0744017816e005e672801780e2005e65a8017800e005e0c38017824a005e274801783f6005e00280178aba005e6538017997a005e66e80178b02005e0a380178282) (ReplayFast.packedGroup 0 0x18001861a000609f8001800200160098a928003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000110022010000000100020001000000000920100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000110022010000000100020001000000000920100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000110022010000000100020001000000000920100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 59, 96, 113, 128, 160, 169, 173, 184, 188, 220, 248, 253] 0x2100000010000000110022010000000100020001000000000920100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

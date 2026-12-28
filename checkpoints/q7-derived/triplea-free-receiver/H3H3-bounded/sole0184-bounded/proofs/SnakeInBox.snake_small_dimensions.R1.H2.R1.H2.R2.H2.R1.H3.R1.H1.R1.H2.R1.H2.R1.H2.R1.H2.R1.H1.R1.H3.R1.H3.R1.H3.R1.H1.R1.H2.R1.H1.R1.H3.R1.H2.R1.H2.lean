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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xede1d98b8e875b0ea41d6c3ad16f90ea61da83a987522d821dacb59076b0db45ad43a7874e302200cc019076b0ebc1dac3ab076b00841dac3b1076b0ecc1dac3ad076b30741dacc1f076b30241dac027076b30041dac0e1076b2f9c1dacbd5076b2f141dacbb5076b2e941dacb8f076b2dec1d3cb6d074f2ac45b740e1981203865ec80e1958a2f6a013cc09004f2fbc013cac917e100660138019876200660108019875e00661d58019876600661d48019980a0066603801997de00665f88019874e00665c78019974a00665da8019978a00665ea801997ce00665f4801997b200665e98019978600665d98019974200665c68019803203865b080e196ee03860708b6c80332d6400cc01916b50e9e1d683a787520e9e5bd83a796fa0e9e5b783a796c20e9e0e98b5a804f0e9c013c3af004f0eac013c021004f0ec4013c3b3004f0eb4013c3a9004f0e94013cbeb004f2fb4013cbd9004f2f54013cbc5004f2ed4013cba3004f2e94013cb97004f2e3c013cb7b004f2df4013cb6d004f2d8c013c027076b2d145a543b187660ec61d88b9087672e141d9c36f170d0e9e1d783a7874e2f5a1d7cbc9075f000c5e543a787560e9e1d38bc687572ee41d5c37117750e9e01083a7874e2eda010c3b500430ec4010cba700432ea4010cb9700432e44010cb85004300845c343a7874e0eae1da8baa874f0eac1d3c3a717290eae1d783ab87562e0a1d7c3b3075f0ebc5b543b3876e0ece1d98b56876f3d6c1dbcf5916850ed61d383b587622e4a1d3c3ab074f0e9c5c043ab875e0eae1d58b68875f0ecc1d7c3af16a90ece7ac83b39eae2d021d8c3a707630eb45bf43a787560e9e1d38b6687570ebc1d5c3ab16a50ebe7ab83af9eaa2cfa1d6c3a7075b0ea45b243a787560e9e1d38b5087573d541d5cf5316790ea61d383a9874a2d3a1d3cf53074f3d4459d43a59ea20e967a78b3887473c341d1ca8d1e0d002e0058dca8743002c6e4439d8016371a1cdcdc500172a0c6df40098012002e582800a872300241c8cb030015001e00480079602002a002c005000f2bec003437b800a0dee57c800686f300141bccaf7000d0dde004837795a6002a001c00500072b0400340018002000e55e800286eb00041bacabb00050dce00083739572000a1b8c00106e32adc001436f80020dbe559800286db00041b6caad00050dae547836b950a2a7a1b4ca8d06d32a0c54e4351950a0d465478a9a869f2a0c1a7ca8d15310d364a0800a869724fc00543499276002a1a3c93900150d1649b800a868724d400543419266002a19fc91100150cee487800a8673242c0054337920a002a19ac90100150cce47d800a866323dc005432f91ea002a196c8ef00150cae005832b91da0022194c00b065323ac004432780160c9e4748008864b002c192c8e700110c8e005832391c60022190c8ad000d0c7e4558006863b22a40034315914e001a184c8a5000d0c1e43a8006860b21cc003430390e2001a180c86f000d0bfe436800685e321a400342ef90ca001a176c861000d0ba642f800685cf001c173c85b00090b9600382e590ae0012171c00705c7214c00242e19052000a16dc82700050b5e378800285ab1bbc00142c38dd6000a15fc6e900050af63738002857718dc00542b78c6a002a158c63300150aa6318800a850318bc00542798c52002a13bc625000509d6311800284cf187c00142658c3a000a12fc61b000509662c6800684af162c00342378b12001a11ac587000d08ce2c280068463160c003422f8b02001a115c57d000d08562bd8006842315dc00142098aea000a100c56f000507b600181ed8ad600020f5c551000507a62a7800283cf153400141df8a96000a0ecc54900050756290800283a7147c00141d18a3a000a0e7c401001107361ff800883930ff400441bd87f600220d7c3f9001106a61fb8008834f0fd400441a587e600220d1c3ef001106861e68008833b0f2c004418d879200220c5c3c70011060e1e2800883030f0c004417b878200220bac3bf001105c61dd800882df0ee4004415f876e00220adc3b5001105661d9800882af0ec40044155875a00220a9c00902a70eac0054151801205461d1800a829f0dec002414d86ee00120a5c375000905261b98004827f0dc4002413d86de001209dc36d000904e61b58004825f0da4002412386a20012090c34f000904661a68004822f0d2c002411386920012087c347000904261a28004820b0d0c00240fb8682001207bc33f000903d619d800481e30ce400240eb866e0012074c33500090376199800481b30cbc00240cd865a0012060c00501830c9400340bf800a02fe190800681770c2400040b9860e0002051c3030001027617f80008137069c0004099834a000204bc1a1000102560ad800881270564004409182ae0022047c155001102360a98008811705440044087829e0022042c14d0011020e0a58008810305240044079827a0002039c13b000101be09c800080db026c002406b81320012034c0970009019e04a800480cb024c002406381220012027c08d0009012e0458004808b021c0004043810a0002020c083000100fe0378000807b01b4000403b80d6000201cc069000100860338000803f0194000401d80c6000200cc0450001005e0218000802b01040004011807e0002007c03d0001) (ReplayFast.packedGroup 6 0x16164c381f28b0729ec2c1c60d0b0718442c1c2ef0b0708ac1a843bd800e0ef22c0ca7b0b0317d4308457f883e15fe20b83688afb16642bec5af06a108861108a7c8af70de42bdc459067915de36b85778dc215de1a285168aeb116c0f94573859a2a1a291ca930a4713d4291c5230ae7107c1b44569925a15a649885698ad22a1a2b8c7bf150115be229856f95ae113a2b6ca810adb29d43df456b950e15ae1f4856986220b2e1658a868acb20d446b45518dae15463708551868a15464ad836a85932a1c164c2c90aa32bbc166454f925a153e498854d85922a1a27cc35d09f30d541a740f7952603de07b84f9820a13e21ebca6907ad05f6337817d82fa29f22a5c1b703f915267418549800a3a12299c5310a4b1904350452389ea148e0d484f88a43103c179451f92ba286a28ec8bf06a1146e5268a928a2f1aac1b5450f93ba143e59789d889cf2a4c273ca4909cf0c54527447984b611e612a847984ba11e627384788a1706341b4450380aa140e29b8a78899f220426744e79516139e54984e794a6139e4c284e794fa139e4ce84e789ce140e49189e489cf2a4c273c98509cf29f4273c99d09cf2204273c4cf09cf1c2c273c75309cf1944281447984ba11e612a847984b611e6549847994a611e64c2847994fa11e64ce847988f2139e273850b93ce142e527850b8682289a23cca9308f329f423cc99d08f311e4285ca530a172614285c50b0a1f0dac287c9e70a1f293c287c341144d142e549850b94a6142e4c2850b94fa142e4ce850b93ca142e336850b8a16143e3aa850f8e16143e54584cf9526133e52984cf911a133a286c95f0a1b104c544450b9526142e53e850b8602142e178850b8e9e142e19c8a488a0f069c283c1bd08a11416228850595ea1132281c2150e6514061838501842a0d4227dca7d09f71d5427dc74f09f71c2c278c30706a113b60da84ed8c8e1a7a275c8b306a1139e23c84e792320daa272c66d06d5138e0548a7a89c317143a944cf86a2133e45984c793d22932260c9190983248c1b544bf84aa12fe13883ee896f1ab425bc6b706d512b614584ad95c60a22255ca8b095722cc46e44a9907e2a2a243c9a7090f267c243ca7d090f121c54944a78716129e46b84a7906a2a22252c0a903e50f9e1f283e787ce129629e86968947159c5444497815e03f2246c64b091b18f41b5448b9136122e44c848b9126122e07e848b80be2a1a244c4fb152512061c8836888ff13e4549447994fa11e632f84798e121d52236c7bf1501115e3df8a80859f0b3c5434455950211560d6828e888f3d347ae43bf877e3912222c3bf1c8511061df8e4081c30384685443f81c2342221dc0e11a0d10de0708d048867038468140198032326a1d8c3b1190510be1d88c80885b0ec463f4425876231f21b9c37318c110761b98c5e88030dcc62e43ff86e6316a010c021189d0ff60108c4c875b0eb461843fb875a30ba1d4c3a917f50fe61d48bf8816702cc5ef43af875e2f3a1d5c3ab177d04960928bae87730ee45ce43b387662e2a1dac3b516bd0e961d28b4c87ef0e945a543f59e9e2cda1f9ca8f13f50fc654789b2855b2a0c15643ef8f8e2a0201bc03714f1087e10f8a7c87db095410f43df8cba0f7e333836a87bb2a341eec98708d90f5e4c289d887ab26744ed43cd95020f36126828c8797198c1e5c67506d50f2654383c9906e0f2642283c995120f1e14c82c4878b26141e2c98703f10f0e20e83c3884a0da21e0c0a903f10efe71c83bf800238ea070ccfd01c30dd467f4021875a008661a802180420382069c0d3077f03541dfca7d077f0d3c1dfc5cd07770de41a843ad87520eb61d683ba80430eb4010c02118050ea605983a987522f821d6c3a9075b0eb45f240b397b202ce5ed80ad815a02ce53d80b38b5a02ce0598a7887772ffc1ddcc150777305c1ddc02717f10ea61d483bb875e2f421d4c3a907770eac5e043a9824a0ea61d48bb0824b0ee4092c125173d0ee65cb83b9973201fe03f83b98ad229ea03fc07f0773159453c40198762006600c8c84876331dc1d8c37718f1006600c83b198ce31d200cc37300330064631437398aa0dce1b98c56803300641d8c3ad076300841d8cc510763314c1d8cc3b076330f41d8c3b107732f8c1dccc03077303841dccc33076f30841dbcacf184503860708c18876330f41d8cc3b07632f641d8cac717b500861d6802180422fa21d6c3ad07630ebc5e943ad875a0ec61d58bc2875b0ea41d6c3b1176500660928018875304941d4c3ad1741049609283a987662e32092c3a9024b0ed4092c3a5024b2ddc092cb79024b2db4092cb6f024b2d7c092cb4b024b2d14092caa7168d006600c8125875a04961d88125804204961d781258756049661c812581c2049660c8125986e04966118125984204965d08125976604965e1812597a604965f48125980604965f1812597ca04965ec812597b604965e88125978204965d88125973e04965cb81259732049609283b78c0e29ea070c02101c30ea4070c3b301c30eb4070c3b101c30eac070c3af01c3009c070c0e1076f0e9c1dbcbe7076f2ddc1dbcc01076f2e341dbcc1b076f2e841dbcbfd076f2ecc1dbcbe3076f2f0c5e9402180420ede1d78bd4804300841dbc3ab178900861d8802180422ed21d8c3ad07630ec45d243ad875a)) (q (ReplayFast.packedGroup 6 0x404166c145059b0b341d8c76b07630b141d8c2c707630f141d8c29f07630a641d8c1210763019c1d8ca8907630d3c1d8c567076300142c142cd89a20b3626682cd96120b3626982cd89aa0b361e882cd87b60b3616683b192ba0ec651383b1878a0ec62c283b1810a0ec625d8368859b2a24166c6ad059b0a64166c14d059b0724166c70f059b0b341d8c369076304841d8c16107630ec41a7476b95161dae029876b86ca1dae533876b91261dae513876b858a1dae4ae876a8f0713943504781952612d23bfc6490eff157c36b477d828a1dde05480fc8ee715d43b9c08503f11db6032834e8ed70a6454447698bd21da62f883508a2b145453c426384c61da63d88a7c87fb2a241fec6c507fb159c1feca7b07fb051438c43f994fa0fe61b583f989ca0fe638d875487ef19341fbc64703e50b6654482d987020b6635682d185a20b6616c8a9487eb04ec1fac14f02650ee60518a94876b09442ee43b38d561b7a1d8c1c503fd0e9e0db83a783860e9e53e83a7933a0e962728754804f009c6084019803200861d8802180420e966338c72804f0e94013c027074f0fe460943a5874e0e961b983a596e60e961d983a587720e9609283a587560e961d783a581660e960138bf486e70ed41b9c3a506e70fd41b9cb3506e72ccc1b9c3f706e72d141b9caa1168d00861b9802180420ff61fd83fd98460ff661083fd87fa1da661d8769959e30f23b3cd0f0ecf1bf468647638ec61d9e54087679b421d9e12e8d9e8ec736843b1c4311b3d1d7e72f875f86f239823adcebf0eb7001c76047599daa1d661f58ed28ea73b743a9c0091dbd1d267978749898a3cb23a3cf0f0e8f261c7884745836e07e235ec92d0d791d0e1b487438afe1d0e1e9844c83eb06fc0fa47418afe122239ec4870e7b267423f473b8dee199a39ccdcd0e731f4c6e7400d802600360068a948e4b031c392c0cb1529174e2e987248e57191c34b47258dee2a02391c64707cd1c863a98a7c8e3329ec38cc07f0e33158c38cc12b0e33029c53c470d8dee18b20e5c70d0397072c53e47179e321c5e2438f1a8e171c44385c70b0e2f1c5c53e46ef81521bba38bc26f0e2f072c11e46e78dce2a4a389c44f0e2705d4225470f817a0cf2337cc9d0cdf19bc64f47098cd62a5a1f5c3eb0e1324bc543470395121c0e411870396422082378ca970de319ac378c52b0d411bbe02f80fc8a23144453c46ed84b61bb612a86ed84ba1bb654986ed94fa1b9e4ce86e6859f0b1c167caa5059d1bae1d983b88dd314dc34b46e7949e2a4a372cdcd0dcb1f7c6e746e3836e07f2366c1c10d9b043411f45bd8b6e16f62de83508d97294454946c995261b2652586c996362942363ca930d8f267452846c590462a22361ca4b15251b0609586bf816e29e2218c27108611af632486bd8a6a1a5a35bc4610d6f116c51046b19076235a356ca890d5b0bdc356caa905f91a9e3cb8691836e29f2340c40f0d031044340c4a30dad11be0da846f8dee0a3a07fc46f01ff034407f4679951619e641886799182236a33bc0a103f1199e29e8667925a1a5a1f3c3e307cf0f9c543465d821a197608a834e8caf226432bc48713bd18e611c863980d608f20bbc1770c7305cc1b4446f8c5e11be07e846f957e18e2139c1b703f509a6134827384e611be54084318f3229f204fc0c3013f027c08342f394da0bce4a98a1a85e3046c178c11f069d0abe54582af91b60abe17888d6855b2a1c156ca79055b1f64156c0f1055b0ab4157c3dd055f0abc179c43108dd007e544801f85e6007e00f82fc8c8b1e3c3e2464394f2190e28c8643961a144a320c2f3151105fe0bf83688c2f185c53d463f813e18e6058834e898b27b4262c4c5152518de4948637890e278217ac2f5151100c60188637954a00da31ac4870c6b11dc4f0403194f200c6027803180d200c209ac13514f518ce19083508c630334315405594f20156027805580d2015602a803681d703ac318c13d0c63013c1a7462f81fe18be5518102843b087453e462d8c8e1b5a315ca890c570a941794629871618a6545862991ae18a641b8a888c4f14c434b46259526189652f8625933a18963cb8a4e8c470a64179462195261886130862188ee11fa30fc88b0c3f21fc1a8461d94f61876309861d961e184230dc92713b104ae0958a7a8c172a04305c1ab051d0b161628a868c1329ec304c5f30c132a5c304c60f0c1307a436c460792ce181e4b1836a8bfb235c545421b843629f22fdc96d0bf725c41b545f984b60a3a2fbca7b0bef15f42fbc3510bef17a430944e58cbe13922f9c5530be7156c54b45ed8ace178e4ae86d68bbf20ec2efc83f0895177654085dd94ee177637f87be8baf2a2c2ebc8d70baf2ca446f45d3836a174e37b82888ba309142e4c25b0519171e188844a89db06b427645c38afe11422e0c9550b831bfc36b45bf930a16fe53389d88b7722842dcc365150d16d622785b58ade16d60da86968433086453e43d594ba0f522d9c6650b671bd434f45b1924616c648c85b18d1e16c61b585b18dae16c61a286e08b5b29e42d6caa9006700cc53c45a5930a147a2c6c58d1ce5164e2c68e748b17162c768458f94f6163e2f886108b1b39ac2c6c37b1cd9162e764858b87223b2a28bc6b30a2d15262a48e8a8b131524746458794d2161e4ec8585930a) (ReplayFast.packedGroup 6 0x33b41d5412599d20492217cc71085d10b6637842c884b31ac212441d98961072200cc4908390ffe6228400875331041ff40278752009a1b9c3730dd5111e7a4844687471c5c1d1c3a30e8d162e3a9858b8eb2162e2c5858d9d7a1d6a2c4c5890f6915262a487c68b13164c2c445498b1a15222c9c5931d0116362c68e7e8b271d9c2c9458d8ebe16323b3ce5d0f911d7e72d875e8ec71f4c3d4443f8fae1f3221dc7db0f9d10de3f3876281c303843d54433887e1f8a1d7c43b0fc90eae21b87ea824b10cc3b340b3816604961d78125824a0eaa3c3c785150d1c663c38a7a8a4b017c29245b18d1616c2387c5670e311b1e1bc870e8d83159c360448b8482122a322c25b0d8d029e29e80a68c5b191454045d1836a18b21fac7bf15010f2641d83c8855b0fd453d415f82be0ab22d6c5d115010df62d6803686df00141be404786da011a038c36f00e1100e004840289eb13d454946f38f8a2a021bac3750de51f0e3e18a808f831f0454042f985f22a22163c2c7150d209e5248a92904b184c53d474f8e9e29f23a6c74d14f91d5e3ab8a7c8eab1d5453e47518ea229f2307c60f14f5208e46f8a8a9043236c545481f91c22a2a40dc8dd151520664108a88902f00244a1463b86ee18ea069c0c501a520561c889128a4f0db429344f789ee2a4a27ec4fd1525144e00388fc87e3144c53c4371890e0fc2044c37101110a2e1458a8085230a44540428f851e2a02144c28915010a361468a808c23184453d48138c1a29ea30ac61514f5146628c8a78826304c453d4133826629ea17bc2f715110cf61bc833c85fb0bf454442fb85f62a22096c12d14f5204646b8a8a806b00d453c402f805e29e22bcc3710af1203e4078a8686730d2419c480d8c2629ea29bc6a10a6f14cc29bc53701f9202646b8a8a900f1f145404801903e2a223ffc0af0ffb014c07e47f994ce1fe64c28a1a8fef24943fbc91b06d51fd606187f581a20d3a3f9c37910cd0f1e54383c786c204fe188813f80a60f1a097c12f027f04fc356433986721ba23f8c4e50d3d1fbe4c387ef94ce286a3f6ca6b14350dce1b98b728ecf1d9c68947eb8ece34523f4cd691add1f9e6c88d968ec71d8c6d347e58ece345a3f1c7671a311f866b48d708fbf35a46b947dd9ad235d23edcd911b311f5e6c88d9a8fa736446ce47cf8ec636a23e6c7631b551d7e3af8e668f931d7c73447c79d1e3a523dace8f1d2d1d6e3ad8ec68eb31d6476d47538ea63b923d5c7671a351ea63b18dac8e931d2479a40218042325a3a3c7471e2d1c5e38b8f208033006465947a78dfe1e9e380844a8f4b1aec3d2c6af06d51e860ae87a182ca0da2082c123020b0414081452580a6149603085258a4a29e23cfc89913bd1e76097879d872a0d3a3ccc65d04751e46234879188b627623c6c1f30f1b15d43c6c46913b11e2e3278a788f0b225c54540a78a6a029e2a080a794f2029e05380fc8ddf1a64377c2790d2d135649483658e0a1a5a0b8c17106cb1e2c1b2c36509ab29ec26ac14509ab133426ac4d309ab1354377c6ef0f0b02a43c2c78d0f0b03f43c2c12b0f0b25643c2c9490f0b01843c2c3f70f0b174c3c2c07f0f091e3653d878d828a1e36266878d89a61e3626a878d81521e36095878d87ee1e362e9878d80fe1b5a3c5c89915151b0653d86c180fe1b062b186c087db02b41f645398a721e2e2958a9687fb267454943ed8e5a0fb60b681f2876302d41a7430987da29f20b8c17106130c44184c31b06132a2c184c89906132204184c89b0613299c184ca8906132c24184c4d306131354184c56706132574184c3fd06130ec4184ca27061329e4184c053061302bc184c0fd06130514184c8db06130c242c1478795161e1e46d84d18c1a134630884d1863a15f2245c255051d0b3649482cd9262112a0b8c171059b226454541f582c207d20b8c36502e313340b8c4d502e30b340b8ca7902e3157c0b8c17109170fa4245c3d109170f6c245c48b09a302b4268c0a90c19122e498848b8abe122e324848b86ca122e24584d1828a13462e984d181fa134629b869689171834245c5a9091707e4245c1f309170214245c369097505c62af8171951605c62688171961205c626a8171891605c63068171815a05c60b88787836a1e1e37d844a8d8f0954363c25d0d8f2a4c363ca7d0d8f2674526417189aa05c65848171899a05c654581718abe05c624581718c9205c64498171910205c65338171911a05c626881718c3a05c63068171845605c62d4817186a205c60fc817183e605c625a8171837e05c60db8171863a05c6549817194fa05c646d81718d8e05c64ba8171889605c62298171835a05c64b68171878605c63708171800e05c60b887878ed61e1e29b82c489171924245ca6709170514245c0a90917174c245c0fd0917122c3c3c5370f0f11bc3c3ca270f0f25643c3c9490f0b1b843b5c6970ed71a843b5c9190dd30a041b5446f939a1a5a1d8c6490763299c1d8cb09076313541d8c95d0763289c1d8c9cd07630ec4237c14508df02a4237c5d308df03f4237c48b0dd10ec626a83b18c920ec653383b196120ec64ae83b1944e0ec62af83b18c1a0ec605683b1878a0ec611483b188de17b2166c365059b2a2c166c893059b2204166ca67059b2234166cb09059b1354166c053059b02bc166c0fd059b))) (q (q (ReplayFast.packedGroup 6 0x2234470c89311c321ec470ca8711bf187446fc61111bf0c4446fca7911bf01fc31148d5950223560a283cc90d72354435ca8110d721ac46fca9304b5237628f88dd9436237654488dd929223764b088dd91b6237618888dd891a23761bb88dd88a6237642b88dd8afe237603f88dd852e190246dc94911b725641b5486b950221ae131886b84aa21ae53e886b933a21ae4ef886b93c221ae2dd886b964a21ae48c886b924621ae543886b91b221ae0a2886b90d62a2a46cca7d11b31ffc46cca7911b3192446cc55f11b30a2446cc6fd11b31dfc46cc6e111b3252446cc36b11b3139446cc2b70ea9235654088d594f623560a288d58152235609588d591aa096a46bc9a30ea9235603f88d5815223560a288d59526235613188d584aa235653e88d5933a23564f088d593be235649688d58b76235654388d58206235607e88d58ffe235654588d58a06235653c88d5899e235632488d5845e23562e288d58a32235612c872091a724b454348af93d222ba467c9e1119f277c467c91910d72204435c88d10d523361318a92916b139443a47b986ba0a523dac7b90f6b1ed41b848ad8b2e22b62d58350914f229c1a7449790ea125e34c849794f2125e28184968bd32a4c2f4c5e9115b22b43b44801915a0d42278c31d09e11f463e88800915f2a2c457c599115f16bc457c89d0af922b627588ad9336146a455ca8b115720d4455c89310210276545809d90a202764408350807b0bd401ec641007b00f404ec09d152922a61a788a98fea229e0dd821c914b27ac51048a39102228e446876891432a2c450c5eb114317d4450c2f111430de4450c351113b22042f348978196225e063889785a21fd243fc87f13bd22462d48a788e3f29ec38fc3510e3f1da438fc5970c2d138638f84e0911f2a4c12d44219516108644986b08833108420cc41906d122260818889955e041a443c0d1110f0d54081488595162216440888593b621fe182881a90fb28ac40d487b8ed221ee1a8887b836e21ee2f5823a90f317d443cc5eb06a10d061a086e690ef013454a48758d3e21d6585869890e729e4439ca7b10e7165c439c61510e708dc28c48718e9e21c611a875490df1794437c5ef152d21b66e6886d8536373a435ca7d10d7286c435ca2110d70d0c435c9e910d71394435c36b10d71c6c1a8486994fa21a6190886993ce21a61a8886989ca21a611887508e3729f438dc71b10d31d44434c21510d308c4412486793c2219e26788679246219648c83f890bf1da442fc1c310bf095c42fc23b10bf17d41a8422f845e217a431c0af14f1218618e83508e131994384485f842a1c822a4c3eb0a931f1416644418882152675985499c9e152242eca7b10bb1974098485b8d4e216e138821e8c4b15fc312c3c30c49216614b83bc802b0c2400ac21d002b005442cc0731529215e36b88578aee215e49188558662276214ac295067918a6314885391322a2a167c2cf150d2146545885189d6206a427ca7b109f157c422c59d102520ce5458833906620422f3ca8b0bcf13ac40d455594f615562aa85e78c2a179e2f388458bde0d4207dc2cb01f703ec162484184d22a4a41fcccf107f1e94666482d950e20b618882c4809729f4025c4bd009706dc025c273009707f4025c4650097119c025c17700970884025c21f0097012c416c123069d118e38082b3850e115a0bccc9f02f305e464e429d88c60a7207aca8701eb0b1c07ac2c501eb0acc07a44eb917613aa0bfc17d02fd20ae1bb85fa8f9b060c1b443ed90260fb61f686d687671b7c1d9c3b30f9920a64c58829924627623f5c9190fd7276c3f5c33b0d3d155e2ab87eb896e1b7215ccde105730ae46ef47e9843a1fa60d082208c47188c54444f1846213c23f3c99d0e411f964a587e58d661b6a3f1c08d0a151f863c083ee8fbf0adc1b547dd879e1f761ec83688bc7158c2f147db93b21f6e19a89de8faf2574513429d853a0cf2150c2a107791f4e0078a948f9b1acc1b5475f9be21d7e6f6875f8ebe1f323e7c1e7152d1f3670287cd9c021f3670d87cd9c2e1f3622287cd88821f3672887cd9c9e1f362c487cd8a921f36759858a8f031e5c3c040f581ea0d3a3e4c18b06d11f1e02b8a788f8b177c3dfc31b150d164e69d8592824b049469147bb9972334a212cc8d19450ea61d484248e330abc38c448b91322a2a1b9c48b150102ce1b980b2804f0dcc013476386e61d8a3dac7bb13791eae46788cc8c0b233c30247a992e6213a2a3c9730a8d1d9e4dc89b68a8b26e42a24601940227fa1cfca010c010e3e1cf838e875b27f44da4027804e0eb23b1c027185502ce0598c268e931d2479e43a39df20e8a2c5c58b1ddd16262c48ea6877f38841df475f9c3e0efa3adcdf51c111d4e6fa8e0a8017002c6ee47478e8e1d4a20ecd331a99038667180e0803300646654401803233221fdc3fb08390eb61d68400816702cc60647599e823d122a4c5491d4502ce0598bf4804f02cc01347499e561d221d1cf030745162e75a858a8b1339542c443bf9c6a0efa222ce31088911067168440801736f400543a19b760e821cecdb907390e6e6db839a8ea736343b1443f9b1210fa21dcd85087510de6c084368e8f359c3ee47179ac61f7a375cd5d0fc1164e6ad87e88b1b35643f440e199f20382219ccf508650ebe67883ae8757) (ReplayFast.packedGroup 6 0x2196540825487f32a041fcca9307f3098c1fcc25507f329f41fcc99d07f3277c1fcc9e107f3248c1fcc91907f30d041fcc3f910cb133c545434195260d064f3834089c32194270c4e11515219e4f383a689c329ec270c0a909c32a04270c86709c30f14270c98309c32604270c14509c32a4c270c26309c32404270ca7d09c32674270c90309c31384482c4eb120b146c482c9e7074d13862708a7c92072224481c10312072a1c481c5bb120724b41ea490195020952433ca8b10cf2a4c433c26310cf2894433c25510cf279c433ca7d10cf267443348ff933a2782432ca8b10cb29ec432c0a910cb2a04432ca9310cb098c432c94910cb2564432c86511ff0f141d3486595262196131886584aa219653e8865933a21964ef8865899e219643289e090cf219c4ef48fd879623f6004817e91f716ec47dc88d11f7040c47dc35111f700143fa46fd95021bf60d6828e86030c0437ec6fd11f32a0447cc1ad051d2276545889d915a22762d5889c8bd70bc42f5c5eb11f30dec1a848c787221e82404c1671013058c404c8e90dad1bf637e88099502202618088099012231e0a288c794f6231e47588c78b0a231e0b188c794f2231e2af88c79026231e2cb88c7918e23e6549825a91bb257446ec96111bb2a2446ec3190add231e54588c79306231e13188c78bce231e4e088c784b6133a404ca8110130c04404c1ad05111f7e4d189e08dfb1f7c37eca810dfb0c0437eca1b0dfb147c37ec9610dfb2a2437eca8b0dfb06b437ec3170dfb2a1c37ec8930dfb202437ec5df0dfb0fac4ec431787d2171a044c4f901f9016e18b805b80b6022203bc0770dfb01ec54a44499d3211264638e9a86031bf4180c3010893112446e48f78c9223de43183f691df1e9417dc1b7047906960d282fa8893261c224c95308931bec224c8d5089329ec224c8eb08931084224c3f708932a1c224c6d708931dfc224c5ed08930a3c224c07f089329e4224c44911df110c31148dd8fbe1bf242bc07f0dad1f7e4a987df8fda2a2a180c6fd0603215c180ca8106031f7c180c8dd0603096c1804869891a1a7a42bca8104a91f7e4a98a1a8dfb215c37ec9870dfb260437ec7df0dfb235437eca7b0dfb23ac37ec5850dfb0f1437ec3f70dfb23bc37eca7d0dfb21a437ec28f0dfb1bf447bc5ed11ef2a2447bc8f311ef287c47bc6d711ef1b7c47bc55b11ef0d2c47bc4e511ef1a7c47bc9cd11ef24b447bc91911ef204447bc81b11ef0ecc47bc2db11ef0c6447bc84711ef28d447bc31511ef212c47bc60107e523ce53e88f3810a23ce4c188f3930223ce4a488f392c223ce27288f38d3e23ce1f588f3939a23ce4df88f3923223ce40888f3903623ce46d88f3863223ce38e88f388a623ce3a888f38afe23ce27888f382d623ce30e8a7890d329f4434ca8b10d3260c434c98110d32a4c434c99d10d323cc434ca1f10d3279c434c9e910d30e9c434c1c310d31394434ca3310d31d44434c81b10d32204434c86911ef0d4447bc215104923ce53e88f3952623ce4ce88f3951623ce47588f3930623ce4c088f3929223ce4ae88f389ca23ce54488f3838623ce0e088f38ea223ce47988f793b623d62f388f5923223d638d88da91e7261c479c5bb11e72734479c88111e7224c479c69f11e71a6c479ca8711e71b4c479c50311e70a54479c58311e70404479c00511e303541a748ef90ae23be3ef88ef91aa23be47588ef878a06da476c40706d123ae53d88eb815a23ae05788eb902623a62af8a788fbf2a043efc8570fbf23743efc8e90fbf096c180ca7d06032614180c98306032604180c98706032a4c180c26306032674180c8eb0603287c180c9e7060327a4180c4e506030e9c180c75506031d3c180c3c5060307ec180c235060302bc180c64d06030d44180ca7906030c043efc55f0fbf276c3efc6d90fbf24643ef48eb94fa23ae54988eb933a23ae4c188eb930223ae4a488eb941a23ae27288eb8a3623ae3aa88eb8e9e23ae11a88eb89d62a2a474ca8104a9237654088dd94f623760a288dd8152237609888dd878a089a435c4eb0a35215e435885791aa215e54588578a3e215e50d88579512215e4a4885792c2215e4ac885791ba215e53e885789ca215e46788579526215e14788578dfa215e471885787d6215e49688579232215e543885791b6215e24688578622215e1bb88578a4a215e22988578afe215e14b88578c82215e07d8857905a215e03f88578b76215e1ae88578c22215e42b88e98dc223a63d288e985e208e2471c9e111bf1a7c46fc9a30919233e53e88cf933a233a46ec8d511bb2a2c46eca2111bb286c46ec95911bb258446ec94911bb147c46eca8911bb238c46eca9311bb0a3c46ec6fd11bb237c46ec81111bb0c6446ec9df11bb1f6c46ec9d911bb121c46ec8db11bb123446ec3eb11bb24b446ec48911bb0ddc46eca8711bb15fc46ec8dd11d30a5c474c64111d306dc474c07f11d308f4473c7a50dc12396178823a914f2a24453c07f114f157c453c641114f0bdc453ca79114f0a94453c897114d238653d88e19026238630888e1815a23863ba88e18ed2238637088e186f2238632688e1869e23860dd81fc91bf2a2446fc89311bf238446fca8711bf0c8446f48e39516238e4f488e391c2238e40d88e39456277a470ca8911c329ec470c88111c3)) (q (ReplayFast.packedGroup 6 0x238e43180fc91c32a042c5c2610519162612a828c8883379c220c589088337f4220c58b0883386422048cf872a233e1c9834e8ebf11243af48af918a2082450c4eb104108d611a88a1950222860d688a1950222860a28288911f058c0f943d595120f562b183d490ef373443bc7d91b9d1536163854d95d21532270c05f09c121be3fa886588fa087242fc4eb0d852136540884d836a0a223e8c72f14351e762728a7c8f171ffc54347158fe21c56272865396261a82300c4810f4905d60ba85eb837a0da22a2c41908a504c609a8131956a04c229bc34f099f07040fc43dd86c22a1a11ac0a9046b2a0411ac145046b003c11ac23507bb261c1eec9cf07bb0f141eec3dd099f133c29bc1b50a6f23dc29bc3010a6f1a5c29bc5030a6f041c29bc28d0a6f260429bc2030a6f29f429bc4e50a6f0e3450f44ed8a6a13b628184ed950e13861b080fc899f2a04267c14505110f7605483dd95020f761e283dd93020f764e783dd930e0f760a283dd87ba133e14684cf836a133e05484cf828a133e4a484cf91ee133e18084cf8d2e133e27284cf8a06133e53e84cf8406041a1eeca8107bb05141444235950208d60a28235801e08d611a828c87730e041dcc387069d08d611a8a1a871b279c4474235950208d60a28235851208d64ae8235951208d60da8235815208d60a2823592b208d64a4823584aa08d653e823589ca08d6180823587d608d64968235923208d62608235950e08d61e38235891a08d2180c49706031a7c180c49f11ed08d61b082358a6e29e202ec05d10ed0856281821580a608563c58696801f003c10ac23511f100e63fa8106801f2a04007c215001f0514007ca7b001f00e4007c00f06032604180c98706030c041c6c38d077323dc1dcc8eb077304f41dcca1f07731b7c1dcc6d707730f141dcc34b07731dac1dcc1c3077313941dcc69f077327341dcc9bf077320441dcc81b07731d441dcc75507730b6c1dcc2750773074c1dcc2c30be50e3611a838d95020e360da828e860329f4180c1b7060323ac1e24215846a0a3209ec1b7027b0f1409ec0af027b1dfc53c4039801e00e64c38039950200e611a803992a600e64ae803991ee00e6544803991aa00e647580398b0a00e61e28039807204f60db813d827a07460e181d1836e07464c081d19292074627281d1941a07464c181d1952607461a081d1933a07463d681d18ea207460e882158d3e08564e688f483a32a4c0e8ca8b03a329ec0e8c6d303a31be40e8c81303a318440e8c21503a313c40e8c5e703a31b240e8c82103a327340e8c88103a30b840e8c69b03a3160c0e8c1d310dd04f6147813d836a23ca026c7a3009b26743aa4039801e00e611a803991aa00e64758039878a00e653e81b6801f286c007ca81001f08d4007c301001f0f74007c959001f254c007c95d001f2524007c961001f2884007ca89001f0a34007c8d5001f0504007c147001f29ec007c28f001f06d4007c00f0073139401cc8e300730fac01cc92d0073246401cca870073236c01cc48d00730c4401cc3770073149401cc6a10073114c01cc57f00730a5c01cc2c5007316ec01cc9df0073204401cc81b0073267401cc2db0073082401cc3150073211c01cc84b0073213401cc6010073151401cc3f30073145c01cc715007315dc01cc63b0073157c01cc1d10a85003e0d5800f9516003e475800f9512003e510800f94fa003e0078039836e00e611e8039847600e609e8039807600e61c68039807201361f5804d809a0ee64ef83b9890e0ee651783b989120ee62138014809b16ec026c893009b2a1c026c311009b114c026c427009b2a54026c0cb009b0134080403994fa00e627680398c6a133a007c1ab001f06d4007ca8b001f23ac007ca7b001f2a24007ca21001f2294007c9f1001f003c01cc9df0073206c01cc48700730c1401cc489007311fc01cc439007300e41dcc647077315f41dcc61301d31dbc3994039872a00e61c9803994f600e61c6803991c200e60dc8039837600e62af80398afe00e63ce803994f200e60b58039854e00e607483bc801f29ec007ca89001f16ec007c893001f1384007c8a3001f2a1c007ca79001f1844007c311001f0a64007c053001f01fc007c035001f0be4007c2c9001f0404007c00f007300e41dc44e194f61386451861c87bb08d41eec30107bb2a4c1eec95907bb28841eec8d507bb27ac1eeca7b07bb23ac1eeca8b07bb233c1eec1b707bb08ec1eec13d07bb0e341eec64707bb22bc1eec73307bb20941eec8a107bb0dec1eec85f07bb22341eec87d13bd0e360fe838d83f20e360b7838d81d20e321a0ca9306830d041d3438f8bea17aa1c6c38d071f0e3c1ee44cf8796087a11aca81046b08d412d4471858a11c60c0836887f313e4543438f871e11c21eaca8907ab20d43e84235951608d6540823589c208d611a83d594360f564c083d5930e0f5654983d588f20f5612a83d594fa0f564ce83d584c60f561fc83d593ce0f5643383d589ca0f561e283d583f60f563aa83d590e20f5605783d5899e0f5653c83d587aa194e3298865923221961b58865856e21962af86d887f3287c11aca81046b2a4c11ac263046b0fe411ac981046b260c11aca0d046b219411aca7d046b267411ac341046b139411ac51b046b1d3c11ac755046b08d4480c4eb1515) (ReplayFast.packedGroup 6 0x6d41d3c8eb074f11141d3c949074f25641d3c079074f1adc1d3c1f9074d11261ac810086832a041a0ca8b06830a3c1a0c1b5068320c41a0c83d06832c8c1a0c81b068323ac1a0c8b3068323141a0c8bb068311141a0c949068325641a0c0790683160c1a0ca21068328ac1a0ca31068328cc1a0ca3506830d04224c6cf08931104496434192b20d0637083418c9a0d060fe8340888b29ec222ca8b088b2c8c222c81b088b22ec222c8c5088b22cc222c8eb088b20c4222ca81088b0a3c222c1b5088b254c222c60b088b2584222ca7d088b1114224c6d108931b54224c3df08931124251c57d0947184c251c87b0947264c251c7f30947200c251c8050d39112653d84499516112659184499036112645d8449878e112653c8449918a112641884498952112622484a38d6e128e0fc81b6889328c4224c9eb089328cc224c375089306dc224c54b089317cc224c23d089308ec224c16b08930584224c36d089314b4224c03b08932a54224c69d08931064224c3eb08a50f7e4ac83df92920f7e1ef84498be6112633084498ce2236a222ca7d088b29ec222c611088b160c222c87b088b2294222c379088b06dc222c23b088b047c222c86f05e110f6545843d84ba10f6408889287db2a041f6c27b07db2a2c1f6c3ed087b2c8c21ec81b087b10f4222ca9304b510f64b0843d8bbe10f61f5843d964610f6459843d917610f621e844592b21116540844587d611164a48445893a111647b844584aa111653e844589ca1a7a220c94908832564220c4e508831a5c220c6e1088314b4220c7fb0883205403a443d8da610f62c1843d944210f651589e487db2a2c1f6c811112508ae409822b845618421e3ca7b078f157c1e3c61d078f204c1e3c31d11590b7e40982df8c220b7e11582df863a187a12ec23504bb2a0412ec02304bb003c12ec2df04bb286c12ec46104bb09741e343c98efe29ea1e3ca81078f0a3c1e3c1b5078f29ec1e3ca87078f0f8c1e3c77f078f29e41e3c3c70793128c1f642d194f60b462af82d18b52204a12eca8704bb09ec12ec3bf04bb2a1c12ec36104bb286c12ec46104bb24a412ec6fb04bb095412eca1f04bb23ac12ec8f704bb1a5c12ec50304bb040412ec25d05a329e4168c3e305a32a2c168c3c905a1100e4c0840390ce0f1212eca7d04bb29ec12ec55f04bb187412ec81304bb0c8412ec5a904bb22b412ec1f904bb173412ec25b04bb0974201c1c308072a4c201c9ad0e410efe50d83bf88c20efe1b083bf87c60efe25783bf93a20efe40883bf91d60efe18d83bf8b0a0efe1e283bf88960efe22683bf810a0efe0ad83bf83461f3216fca7b05bf2a1c16fc36105bf257416fc95305bf252416fc96105bf256416fca8905bf0f8c16fc90305bf0c4416fca7905bf112c16fc45305bf192416fc55f05bf187416fc1b505bf09ec16fc6e105bf204c16fc0ad05bf16a416fc5ab05bf0b7c1dfca93077f0efc201c1f3080712bc201c1f9080711dc201c085080729f4201c57f08071394201c8b508070a5c201c4c10807149441643bf88be0efe22e83bf8d6e0efe2bf83bf8eea0efe1c783bf833208e216fc5ab05bf165c16fc5e705bf227416fc9d105bf0c8451042b994fa0ae61ca82b9872622a2024cdf100933814024c3bf00932a2c024c44900933aac024cded0093012415cce010573383c15cce0d0573387415cc2df0573111415cc3690573394415cc2b908810d9e4be82d193a22042131c92311f108961f185c680472a04011c28d0047008c112ca9304b5008e46c8023801e008e011822586ce089611282639502098e12a826394fa098e4268263943e098e4f382639436098e230826391ee098e13182d196260b46492878284c7287c131c9e704c7286c131c46104c723e4131c8f704c72134131c4e50d3d08964a4822592b20896007822595020896011822591b20896426822584aa089653e82258e2a089647b849e81a73bcc069c82b1de101d64ac807591b601d625b80758d4a2a5a011c8d90047003c011c84d0047008c03aca1b00eb118403ac92d00e901e6323871480eb238c03ac8f70d2d008e46c8023801e008e540802392ba008e482802394f2008e3178023909a008e14480239292008e4ac80238356008e0d9802392c2008e131802391c6008e057802381fa008e12a802394fa008e272802380461a82024ca8b00933aac3af402394fa008e0248023815e008e03c80239512008e32380238c9a008e246802391ee008e0fe80238722008e4d5802388ba008e35b802393d2008e0df80238386008e1128023844e008e1b480238e9a008e2e2802381a6008e16880238806008e21e80238832008e54a802380ea008e038802380460be2482c84d120b1924482c535120b1a5c49648d991b22416549890595022416146825a91b3003c46cca8711b30d8446cc84d11b308d446cca7b11b32364482c77f120b1ffc53c4903950e240e1f183c691b3003c46cca8711b30d8446cca8111b3213446cc23511b329ec46cc95d11b3252446cc95911b32a2446cc28d11b30f8c46cc26311b30f1c46cca7911b3240c46cc25511b120ae41583c291b329f446cc99d11b3246446c490384aa240e45a8a7c9203264438a48f9933a23e64c089e4915f22bc54548f59bc223d65768dde91e73734479c2ab1b9d238e28188e38a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2262818089822a0222367c9870d9f1bbc367c5030d9f03f4367c5bb093f127c4ec469d92ba2a22338c0fd0ce3041c338c1090cc3019c1a7451185021b8224bc45b092f11a424bc791092f278424bc5bb092f0cec24b43e18e822a4a176c16505db0f8442c42338a3208ce288823384660bb617684ea8cab02dc0f946538a7a194e54386538a62194e53c8653816e18be29f862f8a62187e53c860b853200ba302c3cb0d3d173617a85cd95d20bda2e3c8991515171638985c58bd6113a293c44f0a4f2bbc22844fb819a112a251c16b10b11186549846190e221aa22ac3770afd11164f08445964a277a220c7a10883060c10f40398d3e00e634b803989ca00e62818039807229f21cbc24d072f0a4c1cbc3bf072f0e5c220c6f70f9510f64ac843d929210f612a879c8807192453c43f387162a22180c6f706031a7c180c30107e7125c1f9c64d07e716ec2c343ed86220b321dfc26911990eee1968854874f2a1c1d3c89315150e5e126828887270a6c543436787060d9e1c487f4827b0fac09e425d88f6087a09ec2cd019b2a2c066c7c51021008e36c8023962e1b6a007ca81001f008c007c1ad001d01e62af80798caa1b5a007c00f00f308d403cc02300f3033403cca1b00f3118403cc8eb00f304f403cc07500f3097403cc3c700f329e403cc88f00f32a0403cc07908a9097603a825d95160976540825d91760976549825d84b6115209ec8eb027b286c09ec461027b04f412eca7904bb223c4c2413d94f604f650d813d88c204f6543813d91d604f6168813d83e604f6404813d943604f61b383be819b008c066ca81019b003c066c1ad019b2574066c953019b2584066ca89019b2a2c066c317019b0f94066ca87019b177c066c8111125008e0078023846a008e12e802380460336066813d94f604f6540813d951604f650d813d88c204f650f813d80ea04f6475813d91ee04f61c9813d952604f6147813d836a04f61e4813d94f204f636b813d8dbe04f62a9813d8ab604f61a5813d827a0e5e53e839792020e5e0f9839783ea0e5e0b583978afe0e5e27b839791860e5e46483978e120c0a1c9c23507272a041c9c00f072709741c9c023072729ec1c9ca8b0727286c1c9c461072723dc1c9c8eb072703341c9c0750727287c1c9c315072719e41c9c8c5072722ec1c9c5830727154c1c9c55b07270a3c1c9c1b507270e4c1cbca7d072f1c241814393836e0e4e1c98397932607e21c9ca7b072706dc1c9c87b072707e41c9c7310c25033654080cd819a0e4e549825a83a311340e8c44f03a30f3c47640cd80ea033650d80cd91d6033650f80cd9466100a03cca1f00f3286c03cc99300f3264403cc25500f30e3403cca7d00f3139403cc079019b2a4c12d4079862a01e65158079946613ea03aca8b00eb208403acb231035008e5408023804601d611a807594f601d6545807584ba01d621e8075964601d640d807592a601d62548075801e01d61f68075851e01d60da80758c1601d64ae807592b201d64b08075929201d60a38075828201d6475807583a201d603a807980fe01e62af80798daa01e6066807980f20e4e53c839395260e4e5448393872a0e4e1d3839383e60e4e0fc839382d60e4e0e083938afe0e4e244839389ee0e4e229839388e60e4e23a839387260e5e1cb83bb87d60eee24a83bb86d20eee1a783bb8d2e0eee15283bb8a060eee17c83bb806a0eee08083bb85ba1f4a1d3ca93074f11741d3c57f074d0e560df834182c207f2181c6530d3d033654980cd94fa033631080cd88ee03361ca80cd8726033624480cd8572033645380cd88720336066830388be12ba03ac1d100eb2a4c03ac23500eb2a0403ac02300eb2a2c03ac8eb00eb097403ac43d00eb2c8c03ac81b00eb20f403ac83100eb254c03ac4a900eb256403ac94900eb003c03ac3ed00eb0a3c03ac1b500eb257403aca8900eb258403ac61100eb08ac03ac31d00eb099c03ac34100eb139403ac3bb00eb1b3c03ac3f300eb0c1c03ac8bf00eb0c0c03ac30500eb13dc03ac42b00eb110403ac7f700eb2c4c03ac91b00eb0aec03ac52700e90fce30883f383d20fce13383f3863a0fce11583f395260fce1a883f38b060fce1bc83f394420fce3ba83f387e6111650284458c0a11163d584458bfe11164658445872a0bc21ddc079077713941ddca9307771b841ddc64d077712341ddc8f7077719241ddc1fd0777246c1ddc45d07770e9c1ddc57f077702541ddc37d0777140c34c43a789120e9e247845286eb2a4c1bac47706eb06e43a0434195260d0653e83418c420d0623b8341917e0d061dd82b883a308d40e8ca8103a3008c0e8ca8b03a323ac0e8c25d03a310f40e8cb2303a3206c0e8c95903a325240e8c00f03a30fb40e8c28f03a306d40e8c14703a305040e8c44503a301e40e8c34103a31b540e8c37503a329140e8ca3303a328840e8c6b703a307e40e84375801e0dd65408375846a0dd6011837582820dd60a3837584ba0dd61f68375887a0dd653d837595160dd6591837590360dd62228375851e0dd60da837590620dd6462837586820dd6368837592b20dd64a483758daa0dd62728375874e0dd6518837586ea128e2f984a38a5a128e34e892c874f08d41d3ca81074f008c1d3c25d074f10f41d3c00f074f05041d3c147074f0fb41d3c28f074f) (ReplayFast.packedGroup 6 0x1f22249c4e50a8911ae543846b8a7e11ae298846b905a11ae14c8a78846b1a7c11ac699046b21d411ac64d046b29e411ac07d0ca5005611a80158686005600b8015872e00560d68015930e00560da801592c200564ac801592ba005654480158b8e005600a846b94fa11ae272846b88d6124e1f584939232124e49684938982124e2468493950e124e1bb84938a66124e35084938622124e53c84938a7e124e229849380fa124e14c84938596124e17c84938ca6124e0c58493835e124e0b7836888d7237c4f24015951200562e38015898a00560d68015930e00560da8015835600560d98015849a005612a8015892600561f58015923200564968015898200562468015950e00561bb8015862200562298015802a11ae22e846b852e11ae235869d82de1a764ef869d890e1a76044869d80fe1a76329869d8d421a763a5869d87961a7610c869d8c82035e1c087f4811315dc044c8ef0dc1005612a8015898a00564c38015849a005604480158afe0056549801593d600560db8015847a005611d8015837a005601d80158216005608a801586d2005654a8015830600560c68015802a035e11180d7933a035e06b869d88be277a249c987092706b4249c1b509270934249c9d909272794249c4930d3b117434ec5250d3b198c34ec69f0d3b21d434ec6bf0a95198e3a5854591fa087a292c1e10a490c3e370830f81b60c3e1a2830f88320c3e1bb84c081b7093406dc57701b71b8406dc7a501b7095406dc1b701b708f406dc23f01b70a3406dc11101b71f2c06dc7810029035e06b80db81b60d3a11ac235061f29f4187c017061f2574187ca89061f171c187c413061f261c187c949061f1adc187ca21061f2764187c465061f0fac187c92d061f1304187ca87061f0ddc187c31106031b9c2294235802e08d64ae82358b8e08d6054823485f701f43114235951208d62098235930e08d61cb8235836a08d61268235929208d64ac82358d6e08d6510823593b208d63ed8235871608d62668235925a08d62468235950e08d61888235865208d62bb82358dc208d63d2823584aa0bea064c31b102102261878544807306ec1104017872e005e12680178d3a005e2098017846a005e4ae801792b2005e4a48017835a005e47b80178152005e0da80178356005e0d98017802e00e62628039942200e65068039801e00e613e8039819200e601c808994fa02262728089860602263508089950e0226281808991120226188808981120c0607e830186520c0608483018dde0ee2064c9490193236c064c4c101931a5c064c69f0193140c064c33b019303f4064c5bb13c900e605480398072032649680c9950e032644480c98622032644380c98112032606180c987720ca201cc6970073140c01cc0fd0073041c01cc5bb0073032c01cc0c70073276401cc4ed00730d7c01cca79007300e4064c66305b1005e1cb8017849a005e0d68017846a005e47b80178d3a005e20980178152005e0da80178356005e4a4801792b2005e4ae80178602005e53e801789ca005e34f80178606005e350801787d6005e2608017950e005e281801786ee005e44480178622005e07e801788a6005e2dd80178212005e1b080178dce005e14b80178ad2005e00b80c98172032606486cf94421b3e4ef86cf87161b3e4ce86cf89be1b3e54984b4819329f4064c0a901930f14064c9bf0193019c064c71d01930ee4064c75101931904064c0c900ed0c061cb8301835a0c060da830192ba0c064a48301849a0c0647b830188260c06054830183560c060d983018d9e0c06180874189821d0634b87418a061d06276874181fa1d06083874194f21d062dd874186be1d063fa874181961d06063874185b2198e18c881086030934180c8f7060302a4180c67506030954180ca2106030e2c180c4df06030c04331ca870cc724b4331c3030cc71a5c331c65f0cc7198c3a0c0a70e8312643a0c1b7043d1b3e47b86cf88261b3e05486cf8cea1b3e51086cf87161b3e26f86cf86021b3e54386cf925a1b3e34b86cf93b21b3e2dd80a686030e2c180c88906031ee41804675815219d61e281b68a9719342a5c64703f914960f1852583ba152a24bc0c3043908d6292823486031fd425e4235872e08d60d68235836a08d64a4823592b208d646d8235898208d624b8235930e08d60548235835a08d61268235944208d62628235846a0c0613e8301860219d633a86cf89ca1b3e19d86cf94fa1b3e4f086cf89261b3e22e86cf843e1b3e1ba86cf8d4e219a292c69d0a4b0e5c292c1ad0a4b06d4292c6cf0a491b9e1e186e78afe1b9e31286e78dce1d061df83cc8d9f1194367c38b0d9f0ddc367c4130d9f02a4367c24d0d9f2574367ca110d9f1334367c6cf0e830fac3a0c92d0e832a1c3a0c3110e83114c3a0c3290e830f0c3a0c6ed011114961cb852592ba14961958525864a14962098525815214960d68525836a14961268525930e14965108525898a149611a852584fa14963678525925a14965438525911214961888525811214961948525870214961c385258fea149653e852589ca1496292874181fa1d0627c86ef80ce1bbe03186ef84761b363c487ca865301fc194c12b0653188c47440898c7a02261958089865202261928089815202262bb80898dc202263d280898ed6022636680898472)) (q (ReplayFast.packedGroup 6 0x22341a8444190fa28820dec15d037b05940dec1bd0883142c22048ed91262a2a466ca7d119b105c46648df8482216246cc1630ca923362bf88cd82ee23360dc821e9197051400a439791e60e5e1cb8a78814b02941a748c993462792461ca8b1187204444948b184862162454c4eb1525229e4ae88a79512229e54588a78622229e54388a79126229e18c88a794ce2042452cccf114b33340cf4401835a100243bc1a904791d5e53e87578eae21de58d875090df1394181484d906a2132289c9250a272644289486d925a16fa435c69710d71b7c435c92510d7246c435c34b0dd10af615e886b857e1b7a145c28f05172b441454861836a21860d6869690b3095414947cd88161f3620287cc90ab261c42ac45b143521362078a888c9b02b4326c64d109b1cb40f94823925a208e44f89d8902b223c53c480594fa20160a988058372201610f880582fa20160bb869890071034401c3d908951fee05687fb8c9a1f4e39681fc8f931ee43e4c3cf0f930f643e4c3690f9315fc3e2c407089d020653e8081837202060fe80818102087a3dcc44d0f73112c3dcc40d0afd1dd6286844a8ec7022c285449d8b1e127653d849d915a204a209c413151510be545842f94f610be2b384138c22104e115877488230fac208c49d13b1038602980fe816709a4059c2610de5012620980498822012200cc01901c1018603080b2804f009c217442580c21d8a1fdc3fb08491eae1fd8c908f3b0fec6494021804232c2043c08700691e1e32784d486c70d8c3c345658aca2a2a390c1c30e4306dc390c6a70e4329f4390c99d0e4316f4390477590221dd6157877590421dd644688608ebf09a43afca930ebf1e5c3afca7d097d1d360d487cc8027004c54a474b836a1b7a3a0c4eb0e830d443a0c9f70a351c7653d871d8ed22092373ca8b0dcf20d4411467580fe19d62b183f387e604aa329c3eb0ca725ec27d462f890e18be4ce84888b8f1c143e5453f8fea0402299ca930a672674413450b837a142a288c45b03f513c62d484f18c9e1cca251c4b106d1125e23282a0860f2a04183c145051109d6183827584ea125e1a8849791622a5a150c3db054111ae207846b835a10061f2844a8777090413943b7904a0ede278881a8033008400cc401003332d400cc019076f32741dbcad5193d009e0308027804e0ede61e83b798760ede1db83ba882739dc209ce790827226c54544119dd210462868ee6804300841fdcc8707f71934644406196de018603083fb950e0fee2a08b6c80c32dbc030c06116d90066657801887771d8c1fd439790da0e5e43b8a8685db119417643018a6203c211ac949046b236c11ac48d0a2103c6324869681b71e3c3e5403d819600f6063803d8fea00f6078803c81af26743cf401592a6005200bc1bb092d00561cb8015849a00560d68015836a005600b8015802a035e28680d79292035e4ac80d781b6035e4ae80d7941a035e06b823594fa08d627282358d7e08d65448235846a0c061f5830186060c063508301950e0c06298830186220c0653c830189820c06229830180fa0c0206bc24d01af131406bc1ad01af06d406bc6bf01af095406bc28d01af0eec06bc3eb01af2a2406bc4c501af199c06bc5c701af246406bc4c101af2a1c06bc08901af0c4406bc07f01af114c06bc30101af139406bc3cb01af104406bc48701af277c06bc47d01af035c209c0a90651104610f81b686030ddc180ca8706032a24180c6a1060314cc180c53f0603194c180ca79060305ac180c29906010eee54483bb8d3e0eee34b83bb8a620eee29e83bb94f20eee54383bb816e0eee03e83bb8c5e0eee0b583bb8f960eee2e383bb93b20eee4f283bb890e0eee33183bb945a0dd206bc38701af0ee406bc0d700710c3e544830f87160bee18882fa81b7143406d430185f20c061658301835e1f2206dc30f01b70cc406dc0db060329f4180c24d06030e5c180c1ad06030054180c6bf060306d4180c3010777273c1ddc69f077725242724301861e0c06198830181b60c0653e8301872e0c060da8301835a0c0600b8301849a0c0600a83018d7e0c063338301950e0c064ae830195120c062e3830186220c063f5830192920c0646d830189ca0c061bb83018a660c0611a830194f20c061f5830189460c02187c397061f06d4187c1ad061f005c187c015061f2884187c95d061f1044187c24d061f1afc187c667061f2a1c187ca89061f0c4418740db872e036e0da80db835a036e00b80db849a036e00a80db8d7e036e33380db950e036e06d83bb87ce0eee4ae83bb95120eee20983bb86220eee18783bb94420eee4e783bb8d2e0eee1b0846a861f0934187ca89061f2564187c949061f1afc187c667061f2a1c187c38b061f0bec187ca79061f14c4187c76b061f1c7437042fb85f62a2206dc24d01b719d406dc01701b70e5c06dc1ad01b7093406dc01501b71afc06dc6e701b7171c06dc3bb01b7104c06dc94901b706d406dc7eb01b7199c06dca8701b70c4406dc1ab01b706cc06dca2101b7276406dc9df01b70e2c06dc3eb01b7121c06dc45301b71c7406dc6e101b7036c187c30f0e831dac3a0c0b90e830a5c3a0c53f0ad11c764ae871d849a1c7605483288d7f192435fc6bf07ed1bbe6e686ef8546373a373c95d15111b3e0b583bc8d3b06bc1b4454582c2) (ReplayFast.packedGroup 6 0xc1a02dc1b100b5238e29e88e291d702a4475421580be0852026c04d14f923764a988dc89db14c42764523816a148a20ac40d121d10464c3841085170a2c54042ed882a0bb242bc70110ad04c60988a7a8fe726343f944b98972137a489c1cb0479244623e834e9217096c485c4b50479241e0ce8368919b131451242ff85fe278227ec4f709fb2b8427e451d916e1472461c5a9114f15844094739872e1ce639c8a888f4f167c40945a594d2169218dc92d06372a1c18dc31b102106d622581b58f4e06d244fc987113f133444fc4c514451c0638081b5836a2a02435c92d13b120162438804903f1314510480f8c7a236a402c4c5100b28b43f3ca930fcf09a423f46c795021b1e3cb86f28d37147c5444521951214861c285208c571c04315c1ad08ad177e68e85df8386347a2dac0fd0b6b0424083454194fa15060db890a8a470d7c291c45f067904ce0998a7a8967121c259c49913bd124e0b2849382ba124e2bf84938e86124e203856e88931fac1d943cf923212320b3c16302cf059c1e7c5e314f10dd60b1837582da1a7a13cc27906eb0a0436f413382660dd6566812a85530aa41b543638fce29f219fc063069d0c660a284128343068418cc18d09110b6653d82d982560b6609a82d98712197215cc8f30029083643583028293121c0a4c20d0ea103b60da80ed90c203b635080ed85521302071c0cb01c70344071c0c301c7031c071ca8901c70ee4071c2d901c701f4071c62b0fe9030629180c182920f8205fc0bf01831924060ca7d01832a4c060c47701830984060c95901832524060c0c101c7117c071c35f01c712bc071c3eb01c70f94071c3e301c70f64071ca8701c714d4071c0e301db124c34d40e38c92038e54980e392a6038e4b080e38372038e2bf80e3914e16d2060c0bf018329f4060ca93018311dc060c2610183254c060c95d01832a24060c96101832564060c9490183038c060c7f501830864060c21d01830f2c060c1bb018306e4060c34f01830d64060c0c101db29f4076c26101db2334076c57f01db2444076ca8701db14d4076c92d01db192434d40e394fa038e54980e388ee038e13080e392a6038e4a480e392b2038e4b080e392ba038e54480e391e6038e05f80e38632038e15c80e38c92038e0a480e38912038e54580e394fa038e54980e388ee038e13080e381c603b61ba80ed87b203b622e80ed895e03b61b180ed86c203b640f80ed950e03b62ef80ed8a6a0f3a071ca8b01c729f4071c47701c70984071c21f01c70874071c3cb01c70cfc071c3d901c71174071c4af01c70d8c071c36101c7039c071c0e301db03b4224c81f08932a1c224c4ed0893177c1e7c92d10c10cfe53e833f84c20cfe466833f8afe0cfe1bb833f867e0f3e48384c0867f14d41e743198c920c6653e831995260c6623b831984c20c663108319898a0c6618c833f89660cfe545833f94420cfe35b833f867e1126466844986ea11262498449939e112643e84498a6a241a1e7c7f70d350cfe23b833f87b20cfe257833f939e0cfe1b0833f950e0cfe29a833f90c20cfe2ef88c2863329f418cca93063311dc18cc7f50633087418cc1bb063306e418cc34f0633148c18cc35901830f64060c45d095d02fe53c80bf867e02fe05780bf92a602fe4ae80bf951202fe48180bf92c202fe53e80bf952602fe13080bf921e02fe46680bf88ee02fe47980bf92b202fe4a480bf900a02fe1f080bf8a4602fe26280bf829202fe40780bf889202fe05f80c181820c6622f8319854a0c661af831995160c663638319895e0c66449831989a60c661dc8319879e0c66510831986d20c660e4831995120c66408831990360c6618c8541917e150645b854185f2150603f8582889329f4224c7f508930864224c21d08930f2c224c1bb089321f4224c34f08931504224480f920624b2402ca79100b29f4402c377100b06e4402c161100b1fdc402c493100b087c402c87d100b023c402c54106f90cfe4a9833f92c20cfe53e833f95260cfe130833f92ba0cfe544833f94f20cfe487833f88ee0cfe4ac833f92920cfe489833f867e20162298805889620162bf8805836a2016481880586ee201629e88058fee201219fca7d067f2a4c19fc261067f243c19fc8cd067f11dc19fc311067f2a1c19fc53d067f0cfc407c377101f06e4407c7f7101f124c43e433f94fa0cfe549833f86220cfe543833f913e0cfe18c833f84c20cfe487833f919a0cfe2bf833f88a20cfe0da833f950e0cfe29e833f925a0cfe333833f90fa0cfe407833f867e1232489c95312272584489ca7d12272a4c489c26112272574489ca891227243c489c8cd122711dc489c95912272524489c3eb12270f8c489ca87122714f4489c87d1227124c0db4911862224461f18452919b29f4466c477119b06b4466c3e5119b233422847ab854a1b1a240c83f09032294240442d885a1eaa487c3d9121f1174367490d828a1842485c7f50439242628180fc8a2b0a6428ac29b0a2b29e428acb0f0a291b3e15386ce86eb06e41baca9306eb11dc1bac3751213052429142ab855629e2483ca87120f240c483c225120f29e4483c1b510e91ad666786b58d6a33322e4c2410b91241629889058a7a24064818a7891f316841a848f394ce2a2a477c06506f921f634c887d962e1a6a285c8810a17))) (q (q (ReplayFast.packedGroup 6 0xee1f5803b856600ee072803b807600fe293803f889a00fe207803f895200fe544803f8dee00fe236842e80770acc01dc00500770fac01dc429007715fc01dc427007713a401dc3770077130401dca8b0077220401dc88d00770d4401dc03b007f1bdc01fc70b007f11b401fca7b007f1d7c01fc57d0e6500ee049803b807600fe54a803f808200fe022803f828600fe01b803f8eea00fe53d803f8abe1c3201dc03b007f00fc02bc19b00af015c160c36f05830dfc54440bb91322a2a04dca7d013702cc10f407391262a2a019c03300e72a1c039c45b00e711a4039ca8b00e7224c435406f8b761e1a02ec9190fbd015e37b80578ebe015e4a586de808f24a44f040338066011e266804795be011e0f180478f62011e023805780ae01761df805d8dee1f2a02bc23d00af1e2406a40478dee011e02380578136015e3d880578066015e266805795be015e0f1805783e2015e3e58057877e015e3cb80578f12015e11d80579526015e01d80579516015e02e80579132015e44d805780ae222202ec45b00bb1f2c02ec3bf0a0d015e039805781fa015e213805c808f1ec4023c033008f1334023c45b008f2b7c023c1e3008f119c023c1f1008f11a4023c6f7008f1f2c023ca8b008f0efc023c797008f1e24023c23b008f18bc023c4f7008f1e7c023c33f111100ce3978033950e00ce22d8033856600ce0ac8033899a00ce56f803383c600ce0f7803388ce00ce0f8803388ca00ce23480338066011e4ec804788c6011e49480479082011e3c480478dee1f2a019c033008f1e24023c6f70f9500ce01980478f2e011e37b87ca80670564019c23d006708ec019c03b00670acc019c84100671c14019c637006724a4019c7cb00671224019c7e700672784019c7630067026c019c0bb00671cdc019c73f006700cc023c6470d3d00ce19f8033829600ce019804786ae011e4298920806701bc019c65d00670d3c019ca7b006701a4019c4f1006729e4019c05700670654019c033008f00dc023c2c1008f0104023c04715290cfe0a5833f822e0cfa420c23d108308ec420c6f710831d7c420c7cb1083210449ec199127b1b8449ec6df127b143449ecb15127b2a2449ec311127b0c5c49ec2cd1277278449dc73f0d3d210654988418afe210608988418a4e210632e88418d0229ea3d8c6f708ad1cbe22d872f88d21cbe476886a85671c04159415982b21cbe39788408f0f03f43c3c7ff0f0f017c3c3c5030f0f1e1c53c45078c8e022206ac7cb01ab1bcc06ac701052503163fa80c5818a0352231c99d08c7297c4ef427184e2118e134846394fa118e3d88a9282e729f40b9c7f50439022656f808983c60226232808988d202264ec808993be022624380898f96022604481738f2e05ce3c481738f0205ce11e817387c205ce1bb8173833205ce260817392921b7a044c829011311a4044c9df01131194044c1e301131f2c044c93901132764044c9290113115c044cadf0113121c044c411011329f4044c21f011302240b9c6a102e706b40b9c17308c705dc231c50708c712ec231c23d08c71e3c1f0408988d202264ec808983c602264ef8089890e022610f8089843a022653e808995be02260f7808988ce02260f8808988ca02263ed808990520222047c7630479022622b80898f96022628180898fea022625e80898112023e0a2808f88c6023e53d808f8d0204f2044c48701130224047c07f011f19d4047c037011f023c49dc3e1127728e440d49398cc624e639f8a7c926f191c44e446d828a11b249ac69f126b2774499c33b017911561f584558982115622a84528ebf05b43afc64703f91cbe52f872f82b21cbe3d8872f84e229f22b1c27d0ac71c042b1c75f07dd056613f86f282af055c0acc40d02b32a240acc1590ac7102c2b1c1650ac714342b1c72f0ac701fc2b1c5631267159c499ca79126729ec499c0b712670144017472f8e5e24ce5378a8a8e5f1bdc397ca1b0e5f1b5c397c72f126724cc49ac2470d7d24ce4098933815a24ce0f9893383ee2b62498c92514f124be37b83ee924f2b640fb49258c92178a3dfc567102512a625487be9243017c08041138afe044e1f08113822613da2e6ca890b9b069c2e6c1cf0b991ee63dc89218afe248657a8450923f06fc0ff46b18d622a2a094c07f025117062b385c092372a2c48dc8111237213427d491794de115a16bc2d7152d04a60948812839b08fc0e6c1cd047523d66fc88f591ea37da140c9e9143d01ae035821c817b1b8405ec2810aa1029605e80a4922b1a5c48ac701122b1c14144490f8a1a1c321a3c3470a3503561a780d58fea035606a836291f7093c46142f7829a0bda05ac35d016b02d447dc3850529234e1c788d384aa08fa33ac55f0ce9230e0d68288917b1e9448548b986961bb2062c0c506c50ab653d82ad82560ab609a82ad855a22e61c4833e913b014c44ec8d31139027e04f84f8913b0144251c5030d2d120e27a848389ee120e24184a287931c041e446538ca62042010c021198d1e760108cc4804f009c3ce465b9172196e45e8a9682db196c0b6c16d14f1216e2cb889c9007220447d47418e822a4a331c4870cc5012e25d804a83a3200c0e846758cea29ea3d3c79710b518363068a7a8ca3230c53d45c98f4e29ea289c5c91501125e3288512860f102c24b41b184a6) (ReplayFast.packedGroup 6 0x16ec01dc0fd0077140c01dc7010077024c01dc75f007724dc01dca79007713c401dc77f007719d401dc03b01d9066e44c8a8a812723ec540408980820226019808988b6022656f808988d2022654080898a2602265498089851a0226044809394fa0952044c99d0113277c044ca5d151501962d880658d1e0222020c0650083116c020c04101272a1c049c86d151501060198041950201060a2804185a201060f8804183de010602080939512024e53c809380a6024e30f809380fe024e01980939502024e5458093828a024e032809388b6024e56f809383c6024e23480939026024e30880938126066e43f8a66812716bc049ca8b012715f4049c769012717d4049c31d0127206c049ca5d0127024c549406580820196544806580660196540806583de0196233806583e201960a2806591da01960cd8065950e0196168806594f2019614c8065841e01962dd806580a601961be80658c3e0196080806580fe019603282139026084e2be8213800a084e1a7821382420b22107c8991515066e4408a8a82ff01fc0bfc55f02ff1f1c30f40418066010656f8041808205fe144817f8e0205fe32385ec808300cc020ca810083051402040c7906e204205dca5d01ad026e12a82908127096c049c4b50475022615b86e08083116c020c089008300cc020ca8100832b7c020c1e30083119c020c1f1008311a4020c09300831cb4020c7270083167c020c5af00831664020c5a9008329e4020ca8b0083026c020c5bb00832c9c020c8810083224c020c57d00832a1c020c00500831ffc020c04101771fd405dca7d0177017405dc0bb018f2a4c063c99d018f0314063c9e1018f0efc063c7a3018f248c063c567018f0a3c063c581018f1c04063c8e7047d02ee54580bb8b5e02ee2cc80bb813602ee59380bb80ba02ee44080bb8afa02ee54080bb8176031e49180c78ace031a05dc5670177184405dc5810177163c05dc0bb02ff12d411d409b9516026e540809b82b2026e549809b82fe026e4ec809b8ace026e49a809b8136066e380828e82ff248c0bfc91902ff159c06341599516056652e8850818f2a04063c0c702b31c040acc28f04b5031e37080c78aee22f2049c5671025022604480938066024e22d809395be024e23480938126031e06381598ace204a0a9c25502a7096c0a9c3fd14f9039644c89d8818f159c063ca81018f1844063c0bb018f06b414740bb951602ee04d80bb863202ee4ec80bb910a02ee46880bb8afa02ee19086448137297404dca9304b5024e04480938066024e540809395be024e0d68093851e024e1df80938ace024e40980938e5a024e39380938d0e024e34980938d02024e54580938a92024e18c809394ba024e4e280939526024e1308754811300cc044c8fb150100ce019808994ea2a2a031c063047501ce549807382a601ce25883e080df29f4037c21f00df05dc037c17f0d3d015e2868057881e015e38680458ace2a22020c1010083014c020c65114f100fe36b803b868a1b82019c033007729f401dc6f7007712fc01dcadf007707c401dc1e300771d7c01dc6f70077116c01dc089007700cc01dca7d0077133401dc45b00772b7c01dc1e30077119c01dc1f1007711a401dc03b007f00fc020ca8b0083224c020c88100832234020ca87008301bc020c15900831c14020c637008311b4020c21d008329ec020c7f500830014020c57d008321ec406403f91322a2a01dc03b007f00cc01fca7d007f116c01fc1e3007f07c401fc465007f11a401fc03f00830884020c21d0083121c020c9e100831114020ca87008316ec020c923008323f4020ca8b00832264020c10100832484020c5030083014c020ca790083193c020c6f70d4100fe2dd803f82b200fe081803f91322a2a01dc03b007f2a4c01fc033007f29f401fc1e3007f00fc020c20f0083084c020c7a700830c24403403f807600fe549803f806600fe266803f95be00fe0f1803f88ce00fe0f8803f88d200fe01f804191322a2a01fca7d007f00fc020c7f5008316ec020ca8b0083026c020403f94fa00fe3fa803f800a00fe2dd803f81ca00fe01f8041800a010611d8041823e010608a80419516010653d8041910201062be880c807f18b401fc77d007f024c545403b806600ee53e803b899a00ee56f803b83c600ee233803b83e200ee232803b88d200ee01d803f807e01060208045841e0116022805780ae01ce2dd80738fea01ce03980bb9516026e449809b9006026e543809b8e22026e3ff809b94f2026e327809b8b361cca039c00500e701cc04dca8b01272204049c88d0bed01ce37b846c80af22645454045847a011611d80458ec6011619f84fe808329f4020c0b3043900fe01d803f806600fe53e803f88b600fe0f8803f88ca00fe234803f890e00fe10b803f8c6a00fe222803f950e00fe05d803f8b7600fe490803f820200fe029803f8a0600fe491803f94f200fe47e803f8c9e00fe37b86a0807700cc01dca7d0077133401dcadf0077078c01dc1ef0077119c01dc1f10077119401dc469007701cc01dca870077026c01dcae10077088401dc0bb007716ec01dc7f5007700ec01fca8b007f1ffc01fc0fd007f200c01fca79007f140c01fc64f007f166c01fc733007f096401fc6750a3100ee53e803b95c200ee110803b818e00ee065803b8c6a)) (q (ReplayFast.packedGroup 6 0x9a6549826984a209a612d826984d20f9e22d84de86a72a4c1a9c25106a7096c1a9c45b06a72a2c1a9c4df06a710d41a9c6e709ed0ab631b82ad828a0ab219aca8b066b226419aca5710a10566545815991320562156c41d055b18dc156c251055b01ac156c0ad055b167c156c12b055b0a24156c95d0c9d09a65498269896a09a621a8269824e09a6244826988ea1a8a035c63700d7051403541358e0204d632c874a824f2a4c093c40b024f10142ef409394fa024e38380938e02024e2cf8093815a024e03f809390ae024e01f809392b6024e3f8809389ca024e3c18093866a024a035c59500d7169c035c06b024f2a2c093c899024f2a2c093ca93024f295c428406b8e4601ae134806b8c6e01ae214806b8e0201ae323806b87ce01ae545806b883a01ae128806b80d6049e53e8127824e04d609a82ad89e60ab622982ad91320ab625485d6826b0a3409aca63026b1e5c06a4127883a049e2d681278c6e049e21481278e02049e323812787ce049e20e812784a2049e2cf8127815a049e13e812788b6049e093813592ba193a093c4b5024f0b64093c475024f03dc257406b951601ae44c806b8c6e01ae214806b835a01ae380806b8c8e01ae1f3806b883a01ae1c4806b870601ae128806b8b3e01ae2d3806b8b2a01ae056806b826a01ae093806b88b601ae545806b91c201ae130806b88ee01ae257806b8e1601ae53a806b8e7601ae06a806b950e01ae3c0806b86a601ae1a7806b855a01aa09ac637026b107409ac251026b238409ac59f026b02b409ac1350e4f2574327472389ba1072385c70b02b110a631b8429828a10a2388c2390e23024411d470b95161c2e310870b8a3a1c2e53a881a88531074214c63708530944214c28908531074214c4dd08532a2c214c269085329bc214c4290e172a1c385c3e30e17226427d46e78a3a1b9e54586e7912a1b9a351c65d0d471e64351c0910471196658a86e08c6f2a0431bca8b0c6f29bc31bc6f708ad10ee045843b811a08f21cec43b073b0e7432c462d8dee18b6540862d94d2115a1d5c3ab0e21053e0a5814f829e1f9a2efc3e10bbf11cc1b4439b87361c2a2ddc48707c110b637b8722861305ac184441d9516107620e842d94de10b6540842d849a10b219ac5cf066b0cd43a8442d883a10b6545842d94ae10b6549842d94de10b6540842d84b610b60a2828c883b257420ec73114350f3e1e183cf90be2a4a1dac4e50d4509a613483b595160ed61da83cf95160f3e41b83cf8b4e0f3e2ca83cf92a20f3e53583cf8c6e287a134ca8b04d329ac134c62d04d3169c134c59504d316ec134ca9304d309a41e7c25b0de50ea6633842c80930f3c024439798ce0ea2005c397001504962ef81248033177c00cc01908391c462ef8d268e170e5c6eb40218042337a013c02719591bbe2ef8d2a8dcb177c6974659872e3762328c3971bb516ee54585bb906e16ea1adc35b0ca110be18a842e806329e4018c0690061194614f857a8c9f01fc386462d951618b6316864f94ee193e41b864f9022226231bc8210c6f0abc31bc31506a118b6540862d828a0a322ddc5bb1515186e041861b810a08f22ddca6111410ec63f08a80861b02841d842f588ee087a03bc2fd00ef0bd403bc30d00ed16e643588928b3710c43e04589836e0f022a6c8930c35141e5f7850795962fc227fca770f9504360e0810c89e30ecc278c9ef09190436086823a89d3254c274ca6b143d138e2bb84e3962a1b7a1d2c3a514f9122e57f84fe82f3153454340198042006667280188043009c010c02102f332ac0bcc48b02f329f40bcc79d02f305e465a448b804e122e010848b8cde32aa1cbc739072f2a1c1cbc3970917122c54443a78a1a0e9e18b83a6804f319c013448b8dca122e3778a7888d3143427d442f860a0d42214ca8b085322542b24319815a0c62155c7d90555109e202842788160da21fec55f07fb196436b43f38f7e29ea1e7ce49079f12a4723438789760e1e0cf823c86df191c1b7c03f0fe10d5e2968696868b0a241a2c293068b1bdc1a2c3bf0f950d0e37d86d6867f276c19fc587067f1cfc19fc16d0d3d0cce4a4833392b20cce272833390fa0cce1e786a08633167c0f9430982c20da2160c16d05831f440f942958e0a1f2a0d2c1a50c810a461ae8291870e0a5212cc25905232c441d942598db6096636b82598666145a10bca1b042f0d0c51040b588ce02d2109c07f0427157c109c4e30255083e057888e83e3162454041ef8f0a16e20f1ca6f1435010637f87ca80771efc53d4033807600ce53d8033806601065408041828a010205dca8101770dcc05dc28f017729f405dc25b017702ec54940ed952603b648580ed896a03b63b1848881130c4431140418076010653d804180660106540804195be01060f88041808202263808089811203b614680ed918603b624580ed8c8e03b62dd80ed951603b607e80ed964e03b649b80ed8a0603b600a80ed94f203b634b80ed8d4203b633a80ed924603b636d80ed867203b645c876a811300cc044c45b01132b7c044c46901130a34044ca8101130224076c9df02a5024e53d80938aee024e1d9809380fe024e58a83f28113299c54540418066010656f8288807700cc01dcadf0077078c01dc1f1007711a401dc0410077022401dc28900772a0401dc19b0077) (q (ReplayFast.packedGroup 6 0x1c8e1238723937e0cfa378c5b90de32764378ca870de31bc4385c2b30e171bdc385c4570e17005450d46f18a3e1bc654486f186221bc61f586f18eea286a377ca1b0ddf2764377c50d02791b961f586e5925a1b9637284528dcf0fac373c92d0dcf1134372c0c9150d10ce2bf84338dce0da2211c247084706dc211c6f7084702a4211c5e308470f14372441b8dee10ca20cc41908372a5420dc42308351b9e1e8844c886702a4219ca7d08671b9c219c1b70867091c219c1f90867261c219c433024d1b9e0a2845689e713cc53c46e588ae10ce00a8a1a804300842194027804e330a219c4330dc90ebe1d786ee80ef01dc54440d581aa0a32292c6b1123506a63cb81a8887f095421f448389062a4a0ebc1d70a491ace53b86b28c33295c35540658d160192089c11315250cae19588da80972b9402543ef87de2a021ffca7307fd07be44c81ee8917122c244458b925e2a0227ec58b1501098e529826286b712a4423414386b629f202dc14300b50a4627e8a92815702ac148457991f62a02183c16b060d15662ac857887df1e241f745bd846e186220dc41b06d116de35383c08a670d2c272434795260d1e4ce8347868e14ca263ca93098f16dc263c5bd098f13ac26346c383861b0e10383a487ff2a2c1ffc89907fd1ace37f86aa84bb29f412ec17704bb09741b4465589520b1212cc98704b3096432ac3b30cab29e432ac16d0ca91aae3cb87ca885f1b7c217c1b7085f0954217c6a3085f10bc11e40b7816e1aae0b18660826b04d43dd46a384aa19660db86518dbe19461d9865887430e8432841bd81a221920d4c165035305740d4c6a7035329f40d4c431035306f40d4c23d03531d340d4466382ba198e0df81fc8cc3091c37146598f4a08f2125c0c3049501ee0b6807b8cea1b5a02dc07b00b5092e1258659886219661a78659897a1e62327c6db0c9f2c4436f41ef83de193e449878a8c6f1a9c3e5462d83860d8a21fc1b70cc50e8621f83a087ff0ffc545460b8d2e182e350860b866e08d22f1c6f708d9169e49685a7912627922d1c0b5150d165600a8a1e8b13091c2c4457b8f6a1eca279c0530c15005e00b8a7c89c7119c2a044859106179a21aca81086b093421ac00f086b232c46643ff906e20421d4c3ff075106a63d381a9835205da217c19f118d10a60f78429912605e220eca89083b25741ea43fb8cc21e621f3c99b13b50ed612582d8866b2a4c19ac4eb06690e5e0cc836886b708641adcadb04350d4e545835389d601d219aca93066b1b0c19ac827066b27a419ac9ad06a10bee1ac82fb86be19720a8c45102a314340f1407382a201ca156c7f707690a9e37b85e282b3109c2e14135872e0fea018c0ad0063167c018c031026b2a2409ac5a3026b29e409ac07d026b056409ac135054f093c153c38b054f05140954135826a0a9e4c282a7854e0ab62ca82ad8b4e0ab654582ad91320ab612889de854f299c5454159826a05662d1815994f205660188159951205660ac82a7854e0ab61c582ad881e0ab609682ad930a0ab64118a86854f04d4153c985054f0564153c5a7054f1654153ca8b054f2264153c25113bd05665408a68826b056409aca93026b0ab409ac5a7026b165409a4159854e05660ac825a855b0a9c156c159055b2a2c156ca57055b2a4c12d42a7854e0ab60ac82ad95020ab621886f2854f2a04153ca6f151509a6152857a84a32884128c42f10350566128815982b209a613482a7828a0a32134c03104d32a24134c5a304d329e4134c269054f191c153c73b120509a6128826982b209a60d68269828a0a4a128c24d02b318b45404135951604d62f38898825b0bec5444127922e2a02049c2a7005d00c609380318c6e00c60188093812604b6323812d826a04b6355812d8d6604b6260812d951604b644c85be824f18dc093c595024f169c093c159024f2a4c093c25b024f1074093c637024f0944093c1450525036e28b84e28127169c049c59501271074049c63701270944049c15901272a4c049c25b0127024c06dc95d01b7051406dc59f01b702b406dc12b01b7193c14640938062024e31b80938b2a024e2d38093883a024e04980db8c8e036e0d680db84a2036e1c180db8712036e0a280db8e02036e0ac80db9526036e25a80db84b6036e54580db9132036e14680db94ea036e09a80db8f96036e40d80db8fd6036e41480db9022036e3d280db8586036e13b80db8a3a036e25b80db905e036e41c80db8c72036e37880db88fe036e1a780db890a29f2049c15901272a4c049c4b50127096c049ca8b01272264049c25101270a3c049ca750127206c049c51d012711fc049c9850cad01ae53180da80631654018c5a700630cd4018ca9300631074018c4b500632a4c018c63700630ab4018c1ad0063191c018c06b00631074018c2510063168c018ca790063167c018c5a700631654018c0ad00630d4c018ca8700630d6c018c269006300c4049c27b01270984049c093025500c631b8031883a00c6035803184a200c6018812788b6137a018c63700630ab4018c41d006301ac018c0ad0063168c018ca7900631654018c5a700630d4c018ca8700630d6c018ca930063191c018c2510063167c018c50d006310d4018c1270063215c018c489006313dc018c12d006311d4018c14b00630d3c018c1610061) (ReplayFast.packedGroup 6 0x1c14085c0770217031c085c0a90217016c085c2470217115c085c7cb021711b4085c271021706b414940c79132031e00080c7818e042e37f810b848e042e063810b8e02042e540810b828a0a22063c001018f254c063c0c7021701dc085c00102171acc085c5dd02172a4c085c1ad0215031e03b80c78002031e0638131951204c65408131848e04c60af8131930e04c646c813194f204c60548131828a04c20afc00102bf254c3f641438152016a098c24702630a24098c3cd0263063c098c77f026307f4098c22702610336297855880ef000403bc0cd00ef1c1403bc0770287091c0a1c14302bf049c0a8c1450525050e0008143819a050e2188294819b01dc066c247019b2a04066c145051101de0548077848e01de03b80cd94fa03360db80cd83f203364c380cd800203364a98a1a817709542cd4077815201de00080778e0201de4948077848e01de4a98077943601de4c38077930201de50f8077858201de34f80778a661b7a02dc24700b72a0402dc00f00b7051402dc4c500b7005402dc3cd00b708a402dc1f900b7261c512400181520006000805b848e016e05d805b94fa016e3a2805b930e016e0d1805b8a3e016e544805b80b601de1d38a1a80b7033402dc00100b702ec02dca7d00b7091c02dc74500b7261c02dc51f00b72a2402dc05b00ef198403bc16500ef057403bc0b700ef06dc03bc15100ef0fac03bc3e900ef0f4c03bc18500ef278c03bc15f00ef0da403bc48700ef101c03bc21f00ef050c03bc26d00ef09ac03bc0cb00ef034403bc0c300ef0ee403bc07703530b4c0d4c2dd0e49054605d815194fa05460d18151851605460008151848e05463a28151930e05461b981518a3e054654481518cc205460ae815182ca05463dc815182a206a654981a98352162a145c14511bd033600080cd8176033653e80cd848e03363a280cd930e03360d180cd8a3e033654480cd943603361d380cd848e03363a280cd87ca03364c380cd9436033628680cd819a1dd20d1c001034702ec0d1ca7d0347063c330410b848e042e0a281a281770cd405dc3d5017702ec085c10b05170a2c20ec6f708ad0a2e05d828b82160a2e123828b828a0a2e465828b85260a2e2ca828b83460a2e0f1828b88620a2e549828b878a0a2e4c08866817702ec145c28b083b1bdc093428b81760a2e0a2828b848e0a2e00a828b85260a2e42c828b867e078a05dc24701772a0405dc37301770a2c05dc33f01750f5600083d5835a0f563158a80866b10d419ac001066b0f5419ac335083b2a0420ec6f708d90f5627083d5950e0f5619a83d587aa1076540841d848e1076331841d87ca1076211841d911e1076252841d94f210760b2841d883a11be3dc846f952611be3cb86f288472a04211c3e5084711bc211ca9308471e5c211c6f70f850f563158a80866b051419ac4e1066b2a1c19ac247066b06b419ac145066b068c19ac293066b232c19ac247066b0a2419ac423066b29e419ac431066b198c19ac3e5066b0f5419ac855066b078c19ac505066b07e419ac4a5066b0b0419ac227066b059419ac131066b0f0c19ac55f066b260c19ac335098f165c263c5bd0c8510d644c8435800210d621a84c79502131e31584c7898e17563638a92898f091c263c663098f0f94263c46f098f07cc263c165098f15fc263c111089911be4c3846f88ba11be2bf8150840308045404435800210d60a28435835a10d61238435802a10d6149843590b210d650d833e8847091c211c855111d0006054800087031394434433f84b60cfe13883808217091c085c00f021710d4085c8d5021708a41e240018002042e540810b848e042e46a810b84aa042e12d810b84e2042e19f810b82160e06549838194fa0e064ce838193060e061e28381898e18b219fc8d5067f091c19fc00f067f08a419fc3c50869080637b83f483bf1594543415b9512056e1c08136822312a4408410b9196286a000c00102171bdc085c5e30217115c085c6f702172264085c0a90217224c085ca870217226c085c8cb021703f4085c7ff0217140c085ca7902171924085c46f1435033e46780cf80061472000c41b00030004067c797019f1bdc3e540018dee000654980018002033e067810b8e16042e22b810b84b6042e123810b88da0a4a067c41b019f02a4067c247019f261c067c981019f273c067c3f7019f1a7c067c65f019f19b4067c4e5019f236c067c6df019f0d2c50f40018836000637b80018d56000637b80018846000620d8001848e000654980018de200064c380019302000622b8001815200060ad80018f96000612d8001835600060d98001850e00063c980018f2a00061e2800187ee000600a8001867e00060e180018fd600063a580018dae000650f8001937e00060ef8001869600063b580018f4a00061008001898a00062728001847200063a8800182220006085800183a6000654b80018002033e54a80cf8a06033e2ea80cf819e041a0d1c25b0525056e123815b8dee056e20d815b8f96056e054815b82b6068e54381a3925a0cfa0adc41b02b71bc40adca9302b71bdc0adc45702b71f2c0adc3bf02b702a40adc24702b703240adc72302b7276c0adc3eb02b704f40adc6e702b71dd40adc1a302b7287c0adc4c502b716140adc61b02b7056c21947238dee1c8e05487238f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c61f080f18c3603c60df81fc817b000405ec253017b01ec05eca93017b226405ec0a9017b1e4405ec929017b261c05ec45b017b195c05ec465017b0fd405ec6cd017b29f405ec261017b020405ec57f017b0f8405ec4c90dc901de03d8077800201de22d8077930e01de44c80778f2201de4ef807789ae01de40d80778ca601de380807780ee02f651c87ca80ef01ec03bc89900ef000403bc79100ef135c03bc65300ef1c0403bc81b00ef24a403bc6e500ef116c03bc98700ef132c03bc65700ef119c03bc46500ef094c03bca9300ef02f403bc27d00ef11fc03bc8cf00ef043403bc6cd00ed02f603d80bd913202f600080bd8f2202f626b80bd8ca602f638083f480f701ec05ec145017b178c540407b817a01ee496807b950e01ee054807b800201ee129807b80f603c654080f1836203c646a80f1919603c638080f181e2041635f8105820a04b6135812d881e04b6544812d8e1e1b5a082c0a9020b2224082c253020b07e4082c067020b0e0c082c4f9020b1ffc082ca79020b19d436b40f180f603c654080f1800203c60d880f1834603c605e80f1815203c638080f1919603c646a80f1924603c612980f1930e03c622d80f181e204160f8810594fa04164ce810593be041644d810583de04163be810594f2041628181058c92041633a81058d42041636e810589ca04161a5810586921bb2078ca930a2501ee37b807b800201ee129807b820a01ee03d80f18b6e1f2a03dc10500f702f403dc92d00f72a1c03dc0a900f7000403dc25300f71f2c03dc43100f703c403dc56d00f7232c03dc15100f71afc03dc07b025b215c096c6d7025b29e4096c12b025b1b04096c681025903c621880f1815203c612980f1870603c61c480f181e2084e53e82138f02084e3c48213821a084e1a7821384da2222082c0bd020b24b4082ca87020b02a4082c001020b119c082c10504271f2c109c6a704271e3c109c797042729f4109c8870427092c4444105800204162338105817a04164968105950e0416491810592320416054810584a6041654981058f96041621881058ada041646581059112041608282138426096625a825984da096632e8259826e096611c825980fe09663d280228427084c12cc0c704b30ecc12cc07f04b31b0412cc16d022f13cc544410591120416549810587060416265810584b2041612d810587f604160828117822e11fa12cc51704b31b7c12cc64f04b31d7c12cca7904b3014c338420382260d3a078c0a901e30d9c44440bd817a03c60a280f1950203c637b80f188da02f2071c6a707c102f600080bd84a602f62e980bd851602f60d180bd800202f607180bd91aa02f605e80f1913603c60f780f181e21df205ec0a9017b094c05ec791017b096405ec1f9017b1afc05ec697017b1a7c05ec503017b041c05ec203017b29f405ec66d017b09ac05ec40f017b2a2405ec70f017909ae129826b83f209ae26f822881c70a2c071c1a301c7038c135c89b04d707bc135c77d04d729e4135c50304d7192434b40e381c609ae53e826b815209ae0d1826b800209ae129826b8f2209ae3c6826b82da09ae34f826b8cda09ae32f826b84b209ae1358295881e0a5654482958e1e1542135c00104d7094c135c4df04d71e043e54259815209661298259870609661c4825881c70a2c071c1a301c7038c135c89b04d707bc135c77d04d729e4135c50304d7192434b40e384d6038e14580e38152038e0d180e38002038e12980e38f22038e3c680e38782038e0b680e38d2e038e28180e3820e038e10180e382a2038e0d980e38356038e46580e38dae038e0af80e390ae038e36080e394f2038e09580e38d02038e08880e284d702a4135c1a304d70004135c25304d70e0c135c38904d709ac14ac89b04b10a2e540828b8dee115a136c11704db048c3f3426b815209ae1b3810284bb1c2434f42598f2209663c6825983f20966338825982da128a078ca7901e3140c07842138c92084e10986d6840f0e2c103c40f09bd01ee03d81f2835324b407241a3834606a654081a9800206a60a28578834700040d1c253034718ac0d1c6f7030b115c0c2c7cb030b0efc0a8415f8dae057e23686748287261c0a1c45b08c504c625485d682171bdc22b40c78dae031e36d80c7865e145a000c0c70003106c000c0c700031bdc000c6cd0001031e54080c7828a031e08580c7818e29f2085c00102172a04085c0150217286c085c98102170934085c0a902172354085c3c50217042c098c3bf0263070c098c207026319b446b410b9502042e126810b8512042e3808258818f2a04063c255079902de29880b78a7a02de53c80b7825a2a1a03bc57f00ef02a4040405b8786114a000c00100b7254c02dc05b00ef29f403bc077016f050c05bc589016f261c0f1407780b601de53e807780ee02de00080b7848e02de06380b7816e042e054810b9132042e0db810b8e8a042e371810b878a042e0b6810b8bba042e44f810b93b2042e37f810b923a10ba05bc0c7016f01dc05bc05b016f29f405bc0b7021729e4085c0010217091c085c0a9021729f4085c1b70217198c085c74502171174085c5dd0217227c085c6ff02170954085c23d0217193c085c19f04b9031e02d80c794fa031e12380c79502031e0a281f080b7031c02dc0a900b7016c085c0010217) (ReplayFast.packedGroup 6 0xa5622c82958a1a286a055c0ab052b24b4543428b95160a2e537828b8dee0a2e44d828b88ae0a2e40d828b94660a2e4658a2684df2a2c137ca6f04df1bdc137c15b04df12bc137c45704df232c42a415b9516056e537815b8bc6056e37b815b8152056e44d815b86c2056e1af815b86b2056e17d815b950e056e100815b88ae056e2b2815b8506056a135ca8b04d729bc135c5e304d71bdc135ca7d04d722c422b40c381a2030e061826b86ce09ae1dc869a8403005c1a741df9136077e1b081de83eb058448f415f80022612093ca8b024f2264093ca8b024f0004093c031024f29bc093c26b024f07d4093c701024f0acc093c563024f049c0afc7cb02bf0a0c0afc64702bf1ccc0afc0a902bf0ae40afc1c302bf1d2c0afc2b702bf078c0afc85502bf289c0afc15f040307fc100c4c504030d2c100ca7904030584100c16b040304b4100c4c113c907d654581f594de07d610081f58bc607d2135c0011309096605f86de84970a8c5434135905e2082092c58d024b164c092cd51024b049409ac66f026907d61268344837712d426f412b898a04ae25a8a2280830004020c647008329b4020c6ff008311b4020c95300831bfc020c12b00831b5c020c001008301040ddca8b0377157c0ddca79037707bc0ddc92907ad04ae536812b800204ae020812b930a04ae4a9812b815204ae37f812b951604ae3fc812b8a9a04ae543812b849604ae0fa812b825606ee16c81bb871606ee54481bb87fe06ee0dd85b483eb01fc36b41bd837a29f2020c6ff008329b4020c46d00830004020c1f5008302a4020c04104b309ac12cc6ff04b303f412cc50304b31cac49441f5951607d612c81f5849607d64a981f594da07d62ee81f5868a07d613781f5943607d622d81f5888607d2020c24b008329b4020ca8b00831774020c041051710c4145c1ad052509be536826f85e618a2135ca8b04d7226c135c36104d7084c543425980022612125ca8b049709342ee421394da084e5458213907620420faca1b03eb07d45134203916e080e459820388fe080e1378a9283eb131426f41bb92520852000c001151506c649583648353182c36b41a38afe068e2b781a3880a1d0a0acc759088d055e1df834682a3055c1de414393d21c82096c487025b28b41f0406d80da00d2013cca7004d044653a8111835a2a02084c4b5021306fc084c1c1040504161a78105837e044a078c94b01e3256c27240d7999e035e66680d7914a0e5a063c71107c1000600080c794de031e54080c794ae031e54980c7828a144a05ec89b022102ee0dd8910816f06d405bc7cd089901ee20484b8805b11cc0ac4001805a00063808001800201ee37b81b0805b0004016c02d00f7094c03dc6bf00f7080403dc14500f7000403dc07b016f103c05bca89016f143405bc6d7016f094c05bc4dd0d8101ee05e807b828a01ee05e807b80f602de44c80b7815202de05b80bb805a02ee00080bb84a602ee07880bb87d602ee49180bb925a02ee54380bb818e02ee4e480bb83f202ee3a280bb94fa02ee06b80bb851a02ee1df80bb84d602ee36180bb817604161c6810592da1bb206bc00101af094c06bc02d01af02a406bc74501af29f406bc619016d031e00080c784a6031e03d80c7805a031e05b80c78152031e05e80c78e8a031e53e80c781ae031e06381058e8a041630c8a7c81e302f4078c07b01e32264078c0a901e302dc078c02d01e30004078c25301e307e4078c1b701e329f4078c99d01e32794078c1b701e318dc063c33f051902f605b80bd805a02f600080bd84a602f654080bd8b6e1f0205dc6290177032422940b788da02de03d80b7913202de05480b7952602de01680b7800202de12980b7816e02ee49480bb925a02ee54380bb896a02ee10380bb89be02ee54480bb870602ee1c480bb840202ee37280bb819202ee40d80bb902202ee12d80bb885602ee05d80bd8a2602f635f80bd8ee602f615380bd8afe02f61838a788177000405dc253017700b405dc20701772a2405dc1a3017724b405dc9230177246405dc3eb01772a4c05dc07b0177226405dc0bb017b043405ec34f017b233c05ec0f7017b11fc05ec119017b0b3c49840bb92ba02ee28b80bb89e202ee22480bb818e02ee24680bb903a205a05bc07b016f068c05bc899016f02a405bca93016f00b405bc001016f094c05bc301016f29e405bc4b5016f07d405bc4df016f18a405bc4a7016f080405bc811016f2a1c05bc25b016f12a405bc307016f0f8405bc57f016f121c05bc453016f0f8c4ed407786d201de1e88452805b00b403bc145040100b603d802d800200b622d802d930e00b6129802d80ee00b606b802d94fa00b601681f080ef00b403bc00100ef2a4c2d6402d8dee00b6000802d80f600b644c802d817a00b60a1802d94fa00b603b802d834600b6054802d88b600b64c3802d835200b6543802d8f2200b6491802d8cae00b64ef802d88ce00b6232802d84a600b605d802d836e00b61fa802d887e00b600a802d83fa00b63af802d843a00b6350802d8a6200b653c802d80b200b601680b78d0202de36b80b78d8202da016c12b005b2174016c02d01e30424078c1210a9d02f637b80bd952602f603d80bd815202f64c380bd800202f622d80bd8cae02f623280bd84a602f605e80f1896a03c610080f184b6)) (q (ReplayFast.packedGroup 6 0xd3c02ac7fb00ab01fc02ac0550d41023e262808f830a023e09b808f88ba023e53e808f817e023e3d3808f83ae023e3c7808e809f116c027c03d009f29ec027c6b7009f1314027c987009f286c027c185009f04dc027c45f009f1174027ca33009f2a4c027c0bf009f1f9c027c3e1009f1e24027c8cf009f186c027c711009f000c027c04f0237071408dc11b04971474125c1fd049716bc4124247817a2a2a121c775048702f4545421588b608564c38215842a090e28f8a88842b061410ac137042b0854121c293048710c4121c6f70f9508560c282158e0208564c3821588b6085601e821594f6085610b82158d6e085650d8215826e08563e5821591d608561238215848608560d682158e0208560d482158c7a0852123c959048f06b4123c701048f1b54123c55f048f29e4123c903048f0c0c123c075048f1394123ca33017d090e2818243920a03f210ac959042b236c10ac21504871394121c337048729f4121c6970487075c2a542158d32085635082158c9208563fb8900840f254c42a41df92a61b7a0c2c6f708ad05a6543816987e205a628c8169853605a628182c482bf29ec0afc561108904de54581378dee04da0adc19f0c0105464ae81518ace1b6a030c50700c104de537813788ae0902099c2f514f9041611e81058c720412095c24111ed049e409812783b2203208aca81022b0904007410d8e26043634e844e8207254c1a140c382c60652049ca79012705a404940ab833e0e5a03ec469143500f6545803d94de00f6061803d8c5600f6000803d807a01f64c2807d80fa02ae54580ab94de02ae06180ab8ac602ae15980ab8e0202ae2dc80ab80ba02ae32380ab950e02ae12380ab8156040e491810382060436093810d80660436086811592ba04564658115951204561d88206821b0004086c647021b2614086ca27021b1b7c086c4c5021b0d2c086c76b021b1e94086c913021b043408ac239022b140c08ac733022b0454095c031025713e43bb41278002049e5458127930a049e06181278e02049e53781279436049e465856c820700f4081c00102072a2c081c07d0207191c081c9850207030c081c701020729bc081c0ab0207248c081c05d02070fbc081c8cb076501f6545807d818601f6380807d80fa040e0d6856c80fb049c03eca8700fb29f403ec10300fb000403ec03d00fb261403ec0a900fb2a2c03eca6f00fb030c03ec56300fb0acc03ec70100fb01f4095c92302572464095c12b026700cc099c253026704cc09bca89026f0c4409bc40f026f0e2c09bc0b5026f081c09bc30f026f0ca409bc4bd026f29e409bc70d026f182c09bc7f5026f140c09bc531020d04ce3eb813392ba04ce262865882572a2c095ca6f0257030c095c701025704ac099c8cb08ad04ae000812b930a04ae0f18a8a824f0004093c03d024f2614093ca8b024f29bc2dc41038c8e0002061ca8b018729bc061c6f70187091c0c240ab930a02ae53780ab92761f2a053c703014f092c40c407d930a01f62df807d81ca01f610a807d913603f2021c5cb0ea100f6545803d94de00f601e80438dee1f2a020c3610ff900f6545803d94de00f62f1803d808600f603f803d800200f6054803d951600f6537803d8c8e00f637b803d807a010642b804192ba0106544804180fa010653c804189da0106315860a807b1bdc01ec001007b191c01ec043007b01fc01ec03d00830104053c70d014f00fc053c50d014f2574053c959014f2a24053c4e5014f0894053ca87014f0c0c053c3e5014f0004053c647014f1bdc053c043014f01fc053c0a9014f00f4053c03f014f1c34053c959014f1394053c50d014f0104053c95d014f2a24053c225014f2a1c053c303014f01f4053ca79014f1e5c053ca93014f1dd4053c451014f105c053c41f014f0bac053c4ed014f0ab4053c377014f15fc053c7a1014f11740a840439516010e53780438bc6010e01e80438f2e010e54980438002010e0af80438152010e09380439516010e53780438c8e010e37b80438086029e05380ab81fa02ae08180ab8a0602ae0c980ab8e5602ae35080ab866e02ae39a80ab8cbe02ae46d80ab8e6602ae09580ab83c602ae13680ab876a02ae49b8890814f1bdc053c001014f191c053c0a9014f2a2c053ca6f014f0d84053c2fb014f2a1c053c457014f18ac053c1df014f0a0c053c303014f2a24053c137014f19b4053c65f014f0e2c053c8db1435010e37b80439516010e537804388ae010e1218184807b000401ec0a9007b2a2c01eca6f007b191c01ec6f7007b178c01ec03d008701fc021c043014f215c053c95d014f2a24053c07d014f29e4053c4ed014f18ac305404394fa010e54580438dee010e53780438bc6010e4588456807b2a2c01eca6f007b178c01ec6f7007b000401ec431007b00f4021c3eb00870f8c021c3e500871cac021ca870087029c021c4950087056c021ca8b008729bc021c5e3008729f4021c6f7008722c422b403d951600f6537803d8bc600f637b803d800200f6323803d94fa00f6218803d82be00f6054803d824e00f6135803d84de00f623e803d88ee00f6549803d851600f607e803d820600f6281803d808600f60c9803d818600f6395803d826600f622b803d850600f60d5803d826e00f62f6803d822a00f632e803d951200f6055803d807a) (ReplayFast.packedGroup 6 0x69c00e4389925211521c1c5df152501ee1bf807a86571bdc3664327864e0caa085c10b15010d9e1a084b2824f00f40934275807a204a0e9c1d304e9009e337802686cb0be41b2c03506cb04e43b6413d90ea04f634f813d94f204f60b6813c86931bec2f640318b3e00c21a3ca87068f0a641a3c2c5068f12a44084031806229ea1a1c8250687289c1a1c2570c650d0644d8a8a867f0f8c19fc4a9067b25e43ba433595160cd6449852485fb1d1453e4135951604d64608134852b098c4334047933a011a04dc09b150104f6057824a812b180c2ff4093852a003a031c06700c501f6160807d849601f60df807d88ca15fa01bc6f7006f00dc03ec7cb00fb29bc5454037886200de19a8037807a00de09e8037867a00de1278037807600de544803794f600de3de803780fa00de409803791d600de03f80378abe00de53c803780a200de0b18037841e00de0498037806e02560bf809583fa02562c28095899a025654380958d4e025604a82fd8b76111209ec33d027b0cd409ec03d027b29ec09ec7bd027b06b409ec07d027b0fcc09eca89027b2a2c09ec813027b23ac09ec55f027b29e409ec163027b05fc09eca87027b224c09ec2fd027b143409ec13d067f161c12042fd8dee0bf63f782fc867b0cd419ec7bd067b01f419ec33d067f169419fca89067f261419fc1ad067f286c19fc50d067f254c19fc3a704d50cf619a833d807a0cf637b833d867a0cfe13f833f94fa0cfe122833f80660cfe168833f94f20cfe0b1833f91d60cfe0db81fe867b0cd419ec03d067b29ec19ec33d067f04a419fc813067f0b4419fc567067f2a2419fc37f067f0e1419fc245067f29e419fc051067f00cc19fc163067f23ac19fc1ff067f024c084433d95260cf619a833d807a0cf625a833d848a0cf601d833d95120cf6207833d8066137a19ac6f7066b29a422b407d8dee01f603e833588ae0cd65378a8a80fb00f403ec7bd00fb01f419aca8b066b00ec19aca89066b06b419aca7b066b0f9419ac813066b157c19aca79066b240c19ac525112501f6027807d807a01f61f9807d951201f63de807d835a01f653d807d87ca01f6409807d8abe01f653c807d920601f6545807d8dee01f6210807d912601f603e833589f60cd64c283358a1a0bf2084ca930213096c084408981122a22197ca8b065f29bc40841698c8605a2196c987065b013c4ef432594f60c962b3841286272a2c189ca75062700f4209430f80ce23c2047c08f144d0c2e1a88301863a0c06190851a83ef1bdc0fbc99d03ef29f40fbc98503ef261c0fbca6903ef07dc180c3bb08ad07de4ce81f794fa07de24381f7836e07de53481f7897e07de10f81f7830e07de24381f7930a07de53e81f7836e07de53481f7897e07de10f81f7937e07de4c081f7930e07de01e81f794f607de18081f78abe07de53c81f783ee0c2e1ba830b82d623f20fbc1b703ef02bc0fb430194fa0c064c2830194d20c064df830193020c064c3830186020c2e1dd8456860305b4180ca7d0603121c180c1b7060312fc180c21f060300fc30242fd88ae0bf6153824085f723ac17dc16304950bd653d82f58be6204a175c0bf1435073e4008a92803b2a2400ec1cf003b173400ec01d05d70bf4175c30b05d70c4c54a42dd98460b7643c8c2085b3260c50d42d393062882160c1f705832b7c0fe42b9854a0ade058833c85672a2c159ca7b056720d4159c5670e310ab61bf84de826f29ec09bc0ad026f02bc09b42a780020a9e53d82a791d60a9e40481f282cf059c1254045881e0112150ca8705430a8453c42a3870a0d3a14dc1c303f507161a781c5814a071206dc7e501b7123406dc0db05370c942a841c5838a0d0214ac987052b133440f428b8b2223e213fca5f0d55056e0cc815a84df105c137c40508a109ae4ec825386360b32125c92703e5091e3c7824794b21f2a121c33704871b5c121c6e1048700fc121c32d0dd1089608686ac842b2aac0fc4207809e081e3538207849207fa0ebc8a714f5013e02781d794de2a2a0c2c16d030b02b43e9413794f204de2af8812826729e4099c0af0ebd046e53d811b8b42204a02aca7d00ab0954099404f830a013e02a804f850e013e22d804f840e013e545804f930e013e01e804f809e046e50d811b8a1a046e27d811b823604de30e813794f204de28f8137951204de48188928237116c08dc03d023729ec08dc6b70237261c08dca1b0237061408dc2070237015408dc2870237013c08dc4c50237143408dc27f023704dc08dc45f0237117408dc77b0237046c0ebc38f03af1c440ebc23b03af170c0ebca9303af1bdc0ebc6a70f95046e22d811b9516046e103811b830a046e4c3811b9436046e286811b80aa046e143811b809e046e27d811b9116046e543811b844a046e28f8a88809f2a2c027c3e3009f2a1c027c075009f123c027c185009f0154027c27f009f1bdc027c04f0f95023e190861080ab085402ac49100ab126c02ac18500ab081c02ac13700ab116c02ac03d00ab117c02ac45d00ab261c02aca1b00ab1adc02ac21700ab143402ac4c500ab090c02ac70100ab06b402ac27d00ab256402ac24700ab114c02ac7cb00ab023c02ac79700ab1e2402ac4e500ab0f8402ac0f700ab031c02ac61b00ab0bc402ac1bf00ab053c02ac61d00ab209402ac61100ab))) (q (q (ReplayFast.packedGroup 6 0x340d4c103035306b40d4c0eb035309f40d4c28703530a0c0d4c701035329a40d4ca8b035316e40d4ca87035300f40d4ca7b03531a040d4c5ed03532a240d4c0d503530c440d4c1a9037301fc0dcc55f037306e40e2ca79038b09fc0e2c05d038b24ec0e2c781038b0c1c0e2c299038b2a4c0e2c923038b0ab40e2c521038b0e240e2c109038b0c9c32841a98b7206a654381a9807a06a653d81a98bda06a654481a9862206a634081a98dae06a637081a9807e06a60d481c584ea071630881c59422071616181c5871a071613281c58ec207164ec81c58fd607164ef81c5903607161f581c58982071651c81c5860a07161e381c588a607161bb81c58af6071653c81c5860e18920dcc55f0373156c0dcca79037307bc0dcc7eb0373277c0dcc8110373206c0dcc2db037328e40dcc30503730d6c0dcc37103730eb442440e38d3e038e49989e081b303f406cc50301b3227406cc3b10d2d003600680d98e02036614180d9850e036613e80d981d603660d680d9809e03664c380d9807a036626d80d9899a036626c80d994d2036653d80d98bda036654480d991d6036606c80e3950e038e18880e38652038e36b80e38dc2038e0d480e392b2038e13a80e381aa038e30880e3871a038e3b080e393b2038e3f580e393be038e2d880e38f4a038e24380e386ee038e11e80e388ca038a06cc5b915150036380800d85060036143800d84fa0036075800d835a0036081800d836600360d5800d809e003600680d8825f06e453e400d807a003653d800d8bda0036544800d8cce0036543800d862200364c3800d94d200363e5800d83620036475800d842e003650d800d944200361cb800d909e0036286800d94f2003614c800d95160036072800d9132003632b800d87d60036260800d8ad200364ef800d88a60036416800d86ee003605c800d945a0036402800d87c20036549800d825e003640d800d82de003627c800d87320036006837c81b300f406cca7b01b317b406cca8901b306c406cc0d9038b02b40e2c0af038b29e40e2c55f04e9036601e80d994d203664c380d981fa036608380d98682036606c81c5876a071606a81c5903607164ef81c58636071651c81c5860a071650d81c5842e071651081c5952607161e381c58a1a071640281c58712071646781c582de23ba0d8c503036322740d8c8e90351064e34b81938d42064e19b82a8824f1e04093ca7d024f11ec093c47d024f12d4093ca93024f12ec093c4bd024f0294093c309040d040e1418103850e040e13e810381d6040e0d681038326040e0d88103807a040e53d81038e02040e545810389fe040e53681038206049e40981278716049e09381c58abe071613281c594f207164e881c59066071610981c5950e07161b381c5838a0eee29c83bb925224520e2c2d5038b1a7c4e74103807a040e53d81038e02040e545810389fe040e4a98103815a040e1e4810394f2040e08181c58dbe07162a981c58ab6071616181c5838a0eee1c683bb939e24520e2ca6d038b206c0e2c833038b084c0e2c277038b2a1c0e2ca97038b01040e2c52b038b24544e741b18e0206c654581b189fe06c64a981b194da06c64c081b1925206c626a81b18d3e06c644281b183aa06c616a81b18362071605681c5871a07161e281c58fd6071640d81c593b6071635381c58766071613b81c58e7e15ea0d8c03d036329ec0d8ca8b036329b40d8c81303630e2c0d8c55f036309940d8ca7903630eec17a41939516064e536819381d6064e14381938506064e0d881939252064e4ec819381ca064e1a0819391d6064e0c980fc836300f40d8ca7b0363254c0d8c701036306c40e2c77f14f106c601e81b194f606c60d681b181d606c614381b18e0206c62f681b1838a06c60d883b992062a220d8c8e303610d9e0e287fe85af018c1a741a182ee06861b481a194fa06863c081a081ef2a4c07bc4f7096903ae14180eb81ee03aa0e2c3410771066e17082d681ef013c47b40eb84fa03ae14380eb850603ae38080eb94d203ae1de80eb8c8e03ae32480eb8c7a03ae53c80eb81d603de46d80f7923203de07b819b930e23da07bc9d901ef07bc54540eb8c9203ae53c80eb8c9603ae31e80eb82da03ae07580f7930e23da075ca6901d7289c075ca1b01d703ac07bc0f7033727640cdc1ef151503de53480f7807a03de53d80f787d603de26080f7925a03de1a580f793ce03de54380f782a203de36d80f7952603de18380f78ffe03de54480f780fe03de02280f78f9603de0cd80f7862203de14c80f78c4603de22980f793be03de16780f78a4203de1bf80f78afe03de40280f7821e0712075c4c501d729a4075c03d01d729ec075c34101d70d9c075c9d901d71f6c075c86b01d70c6c075c4c101d713c4075ca8701d70d2c075c9e701d70c1c075c15101d71b6c075ca9301d71224075c0f701d7031c075c07f01d70114075c07d01d703ac31143bd877a0f060b683c185060f0647583c19252161a1dec287077b19241deca79077b07bc54543bb83de20ca1dcc3610773084c54343b58682127a0c9c5030327064c48a43b18d420ec653c83b18cea090a1d3c6f70ae10e5e2628a20871b17641c6c341071b02b4484438b807a0e2e3098a7a84e327ac138c40f04e3143450f41a784e21eca09bc5030a8502a60548136803b) (ReplayFast.packedGroup 6 0x6a60eb81a9815a092a0d0c0af0495057e4c2815f8002057e4c3815f82be068653c81a182c606861f981a1815a092a0c6c30d0a6d05de0e0867682932a2c0a4c8350bad050e01881438002050e53d8143815a050e2ce881481b71c0406d412d92a604b65328a1a82070864081c7e3043903f61f580fd87c6276203bc077052503ae01a80eb82421db206cc2ff13b103561838a86818305dc060ca7d018310c4060c78101831e5c060c43b034102f60d6831680ef003414640598dc2016601f86e8802b0d6400ac475095d0036006801594de2a2a006c015001b03ac006c701001b0a1c006c03d001b29ec006c5ed001b2a24006c1ad001b09f4006c283001b003402cc05900ef2a2c03bc84f00ef226403bca7900ef01dc4814059807a016203bc30300ef00f403bca7b00ef2a2c03bc0d500ef0b5403bc07500ef09dc03bc32f00ef20c403bc83d00ef01dc05ec5f3017b0f7c05ec52d017b083450f4077860601de06a807785aa01de54580778dc201de0e2807783aa096202cca7b00b306c402cca8b00b323ac02cc0d500b303f402cc34100b30d8402cc20700b32a1c02cc6e100b3071402cc30300b314ec02cc52d00b30afc12c400d802a0036075800d8e020036081800d850e00360068059835a016613e8059850601665458059807a016653d80598bda0166544805981aa016603b80598dae01663708059807e01660e280599026016630880598a1a01664ac8059858601661c6805983d201663b080598fd6016611a805991b601663d280598606016634f805986ee01661f5805986360166229805980b202f653c80bd8a5202f629780bd903602f632d83c680b30fac02cca8700b30a6402cc1a900b3016405ec2cb017b0e2405ec18b017b2a4c05ec369017b1a9c43b4077807a01de53d807781aa01de2f68077951201de2af80778ab601de2a9807794f201de0f780778fd601de03b80bd91d602f60d880bd81fa02f605e80c18182036628680d9881a036636f80d983c6036650f80d985b2036616180d9930203661e280d98b0a036626280d9869603660e180d98d4e03660b080d9825a036635180d98ed603661b580d987c203664ed80d994fa036634180d98292036640d80d98e36074a060c107018316d4060c0fd018329e4060c1ef018301fc060c63101830364060ca87018316e4060c92d01830f14060c5850183276c060c67101831a9c060c1610183121c060c16b0181036653c80d980fe036654480d9853203661b2832880ef1fac03bc55f00ef29e403bc07f00ef17b403bca8900ef199c03bca8700ef032403bc29900ef036403bc2f900ef06a403bc1b900ef050c03bc4c500ef072403bca1f00ef236c03bc37700ef063403b41b981ca06e610b81b9944206e64ef81b9871206e65168a928287199c0a1ca87028706a40a1c7eb0287050c0dcc6df037328340dcc8db03730ddc0dcc18d0373114c0dcc3eb0373276c0dcc487037307dc244418d8c4a06360d7818d8afe063653e818d86d20636549818d831a06e60c187a683530f6c36741439302050e4c181438da2050e50f81438d46050e32881438696050e53e8143828606a61c081a9952606a61f581a98d9e0e2206cc5ed01b32a2406cc66701b32a1c06cc29901b3143406cc40701b3103406cc6df01b3078c06cca1f01b30b6406cc98101b3131406cc34b01b3194406cc6a301b31dac06cc36b01b3050c06cca7d01b3016406cc37701b30f8406cc38101b3241c2b44015802a036601e8a7a802b2a2c00ac0d9002b00540d4c00d035306b40d4c0eb035309f40d4c28303531c040d4c681035300f40d4ca6f03531f2c0d4c5ed035328640d4c84f03532a240d4c85703531b5c0d4c6df035329e40d4c1a903730ab40dcc4df03730e140dcc667037322640dcc9810373081c0dcca8703731fac0dcc44903730c1c0dcc7a5037319440dcc6a7020906a626981a9811206a65438666807300e427c40d99516036600a80d9801a03660d680d981d6036614380d98506036638080d994d2036601e80d994f6036634080d991d6036606c81a9817a06a60d481b994321b5a0d4c07f0353157c0d4c567035329e40d4ca89035318c40d4c89d03530f140d4c671035312f41564041854a01061c28522802b2a2c00ac1a9002b06b400ac0eb002b09f400ac287002b0a0c00ac701002b06e400ac6d7002b1b8400ac1c5002b084c00aca79002b02bc00ac503002b090c00ac041002b03f400aca87002b0d0400ac303002b14ec00ac52d002b0afc00aca6f002b005412cc0d504b3204412cc61104b3099412cc83104b307a454b42438bb6090e409824394ea0052109c8eb09d9071634b81c584861a820dcca6f037306a40dcc1ad037303ac0dcc27d03730a1c0dcc28303731c040dcc03d037329ec0dcc55f037303540dcca79037307bc0dcc03d037329ec0dcc55f037329e40dcc5ed03732a240dcc55b0373154c0dcc8110373206c0dcc27703730b6c0dcc1b9038b0714109ca970427240c109c303042714b4109c3df042708345134207807a081e53d82078abe081e53c82078bda081e54482078ab6081e2a982079022081e40d820784ee081e16d82078372081e0e28207952e081e4818207925a0d5a0e2c2c3038b1e6c12c41b98abe06e653c81b98ab606e62a981b98e1206e618189028353)) (q (ReplayFast.packedGroup 6 0x1e400943b58efe004a1d8c00107910eb6000871e874f00042aa43998bd2004a1bec00110e50dde456801286d7000442743679146004a1b2c0010c190d5e3bf8012868b000438c432f80021872196c68100250ca600085f6864f17b4009431b8002163a189c0010b050c262be801285ff00042c042fb8ab6004a16cc55300250b4600088248587179400942bf8002183a154c56700250a9e2af8012854716bc00942938b32004a143c59100250a0e2d5801284fb16a400942778bea004a13ac5ef002509b62f8801284cb000430b425980021842123c0011025064e000861482bf004c0afca8b02bf16840afc59102bf12141454143866a0f7208bc00105a103f600080fd89a2004a079c01301e701fc079c567022d030e0d680c2805f14d4017c503005d032606480f391322a2a064c15f01930324079c04f04f903260a180c9819203ce12c80f381fa03ce0c980f3850a03ce079824783f2091e54582479036091e19782478952091e1238265800209960098265810a09960b6826584b2099637b82658e76099642782658f9609962f68265950e099653c82658d4e0996544826582d6099654982658afe09963e28432848f0004123c2db048f05b4123c705048f1354123c929048f091c132c84304cb25e4132c52b04cb176c132c69f04cb09dc132c2d50c11064e120819384b20d120a1c0010287050c0c9c0c9032709640c9c19304cb09d4132c07f04cb09f4132c26504db1784136c3b704db260c136c26d015109f64c3827d93b209f6494827d882209f612c827d89f609f626c86ee84db093c37742658002099629882658a7a099653c8265950e0996057826589e609961f98a8883270cbc0c9c013032716840c9c5910327050c0c9c259032712a40c9c19304cb261c132c41104cb0cb4132c9d904cb0944132c92904cb13642254193815a064e064824a828703240a1c04f0287090405440fd808603f607e8143809e050e0af81438326050e1278143828600da0c9c12d03270f940c9c19304cb1dd450d40fd802603f607e826587d6099649482658d260996346826586360996021826584d609963ba82658d02286a0c9c4a9065d03f602189d881932614064c00101931bdc064c26d01930994064c259019300c4064c5c901930bcc064ca1b0193085c064c6d501931434064c95901931ccc064c0370193064c064c53d01932a1c064c0fd01930324225426d91322a2a132c01304cb00c4132c26504db1bdc136c64704db00dc136c26d04fb170413eca8904fb24a413ec9050d2d09b6009826d84ca09b6216826d84da09f602b827d84b213ea136c89915150996132826d91322a2a132c01304cb0964132c05704cb261413542598e02096600685708463095c118c23106c5093626f824d855a0a8a09fc13f150d091e53985c684872a2c121c4eb104107fe02781fe843306845494213809e12ba106c0011875004e0008a7a80230044009c0b90025033641c80cc840f1c24103c0f10aad029e49180a7814e081e25b8a96807b1c0c01e41f7951207de41c81f78aba1b120ebc79704d9074e02981008393283c32241b98bf6149a0a2c60712fd029e35480a78d4a130201ec6c5007b029c32a4001807a000654080018002051623c8145807a05165408145849a05161468145807a05160a28a80835313140d4c4b5143d068e44b86ac815302a40f9419b897a066e20782ac832309040c8c27303232aac3a24167890e059e23b89da82cb1bdc1234043930a010e0008043930e010e0218165909e059653c82fa82bf0e9c540415d9036057628083b68087010c0aecb2d02bb09040854043965a010e021815d8dee05760ae815f801a115a0aec04302bb1bdc0aec98502bb00040aeca7b02bb261c0aec20f02bb29e40aec55f02bb057c0aeca8902bb2cb40aec31302bb23ac0aec27502bb12a40aec2a702bb16140aec1f902bb254c0aec16502bb05740b3c49302cf23740b3ca9302cf0f0c0b3c6a702cf07dc0b3c4e710b5010e4c280438002010e53d8043930e010e107804394f2010e2af80438086059e59681679502059e0078167898a059e0d681679516059e2748167943e059e47581678826059e28681678b0a059e25481678322112a021c98500870004021ca7b00872604021c98300872cb4021c9870087283c021ca19008723ac021c16700871614021c20f008707e4021c2a7008705b4021ca790087070c021c70100871bdc021c61d0087157c021c22b00871b64021ca8b0087104c021c1e900870844021c745008729f4021c1a100872a4c021c4eb00872674021c5e70087068c021c6c900871ebc021c07500870d04021c3390087066c021ca870087010c49041a38602073a0d0ca810343096c1474167965a059e12781679502059e37b845682bf057c0b3c98502cf261c0b3ca8102cf23ac0b3c6f702cd057e0af81a1930a068600081a194f6068659681a18342068e0b681a38bda068e37b81a392ba068e0d181a9943e06a62628114834726140d1c1a1034700040d1ca7b034705b40d1c5ed03471bdc0d1c7010347159c0d1c22b034705740d1c1650347260c0d1cb2d0347283c0d1c24f03472a2c0d1c325034720dc0d1c8ab034712a40d1ca8703470fa40d1c28f0347068c0d4c44d03530efc1e741a1930a06864c381a1800206860d081a994f2) (ReplayFast.packedGroup 6 0x1e0403bc07701830304061ca8901870c94061c2a9018720d4061c8eb01872434061ca870187031c061ca7901870364061c3eb01870f6c06140d98952036619e8356818f20d4063ca87018f20dc063c4a9018f2a4c063c02d018f0054063c249018f0c1c063c0c3018f0fac063c549018f1134063c90f018f0e542bf40c393b2030e06c80c393c2030e44680c3890e030e1ef80c681830054060ca8b018302a4060c0c101872a1c061c893018724b44ec40c19516030605480c1802a03062dc80c18186030653c80c1815e030600a80c184fe030654980c18f9603063c080c18862030601680c181520306060810981a204261a0810981ee04264f0810992760426317810982da0426323807c81ef0fac09f40d193b2034620782528183030c060ca790183014c060c015018309fc060ca9301831f2c060c789018300b4060c0a901830924060c16301830bb4060c0d101830d04060c9d901830fac060c195018324a4060c26f0181034617680d18192034605a80d18186034653c80d18532034602980d1802a034613f80d18f96034605480d1849203462b580d181a203de4f080f787d604fa068c78101a31e24068c43101a3121c068c62f01a3034439e40c3802a030e54580c384fe030e3e580c38f02030e3c480c38862030e05480c38192030e12480c3818603de4ec80f793c203de1a080f7912603de24380f78c5e03de39f80f78e7a03de54380f790ea03de05a80f780be03de17680f781a203de1f4817881a310c4068c18b01a3043c068c0d101ef053c07bc23901ef1c442f540d1861a03460288920818700b4061c3eb0187030c068c335150d030e01680b387d602ce1ab80b3925202ce188877481532a2c054c56d015309fc054c7cb01531e04054c9850153261c054c249015302a4059c8eb016705b4059c1f901670cb4059c4df01672864059c32701671b5c059ca8901670a9c059c19b01670e14059ca79016705ac084408d8dee09fa042c0d1010b1fd4042c63f010b0d7c042c38504d1014621880518fea014653e80518f0201460eb82d6809f0d840e94015951600565378014806f1a5c01bc72b006f05b41254015802a00de37b87ca802b00b400ac015006f101c120402d8e0200b60068456802b013c00ac8eb002b0054016c0a9005b07e4016c085005b1a9c016c037005b2a24016c051005b2a1c016c903005b0fcc01640519526014654580519126014640880518d62014625487c8806f2a2c01bc2a9006f00b401bca87006f01d401bc835006f0b7c408402d809e00b600a802d815200b60b6802d8dee00b61f1802d879e00b6254802d867a1b5a00ac6f7002b191c00ac015005b2a24016c2a9005b0834016c6d7005b0d14016c33f150d00565458015822e005653c8015930a0056203801591d6005621880159206005620a801580ea005600a802d806e00b61f2802d80a200b60b1802d852600b6151802d818600b60ff802d89d600b628e802d811a00b6549802d8f7200b62bf802d81ee0bca00ac117002b29e400ac903002b10c400ac647002b0054016c985005b101c016c6f7005b085c016ca1b005b00b4059c2eb0167256438a402d809e00b637b802d91d600b6203802d8f9600b6353802d848200b60fc802d930a00b608b802d944200b628f802d94f200b6519802d951200b603a8902802b013c00ac8f7002b1bdc00ac327002b2a2400aca8b002b1f2c00ac8eb002b00b400ac01501672a4c059c16501671a9c059c797016707e4059c1bd0167066c059c117016729e4059c0410167240c059c201016701d4059c127016722ec059c8b301672394059c309071500b6027802d8ee600b608b802d94f200b60b0802d837e07fa00ac6f7002b013c00ac8f7002b0cb400ac327002b2a2400ac7cb002b23ac00ac0b3002b29f400ac781002b0cac00ac4df002b0ab400ac385002b044c00ac015005b050c016c24d005b0634016c473005b18e4016c1c1005b045c016c1ff005b29e4016c16b005b00b40efc0ab03bd044e54581138dee044e3e581138f2e044e3c08113809e044e47b811387d6044e1f1811387ca044e1ec81138fba044e54381138d3e044e2bf81138226084e004821380ea084e272821381ee084e0c6821392b2084e24b82138faa033a059c4770167050c059c3e301670f64059c7dd01672a1c059c57f016712c405941438286084a059c0b30813122c03a417f854e05fe53c817f815e05fe0b1817e83eb12ec0fac1f506d1101e54084078dee115a11fc3df047d10163a5828e87ff09941ffc7610dc10ff601d8a8887f7098403b43f583f60fd60fc83f595560fd61ab8a7887e70a9c53c429b930e0a6e394829b85360fce0e18214836309042fc40018002204a0aec00102b9004e0d8801286930d2400942f580020bd2047c001011d0d0e0008342864b000419243ef8002104a1efc87900250a2e1458012808b0114009411b8002046a1ebc3fd002505460a8801287ab000438e42dd91a6004a159c2dd0025015e02b8012841b00041594125841a04921d4c20d07510f4e00083f286330c64009417f82fe004a01dc001007504a60948012879f000420943cd8a2a004a1e4c00109390ede00083b6878f000440943c390b6004a1e0c3df00250ef6404801285bf000416f43bb80020f1a115c00104550e3e1c7801280f3)))) (q (q (q (ReplayFast.packedGroup 6 0xb613f802d8ada00b603b802d848200b6035802d805a015e02580578a1a015e3af805783fa015e02b806f82de01be544806f862201be166806f93c201be34f806f890e01be516806f927201be040806f80de01e65108079929e01e2028ca7500a30304028c43100a31bdc028c05d00a309fc028c56d00a301cc028c07700a30904028c06b00a300b4028c04b00a31434028c64700a31a9c028c11700a3015c028ca7900a32a24028c051011b0054046c0c7011b09ac046ca87011b0d04046c311011b03dc046c13f011b2784046c155011b121c046ca2d011b24e4046c21f011b01bc046ca21011b253c046c17d00f312ec03cc5c5047901de37b80778ada01de12080778dee01de02e807784fe01de53e807780ee01e6475874480ef29d403bc6f700ef017403bc56d00ef04ac03bc0c100ef10c403bc05700ef2a2403bc07300ef00b403bc04b00ef143403bc6a700ef045c03bca7900ef014403bc01500ef031c03bc26b00ef2a1c03bc34100ef03dc03bc13f00ef278403bc3db00ef256449c405780e6015e53a8057805a015e02580578a1a015e37b8057802a015a039c6f700e715b4039ca7500e70174039c0c100e7261c039c6a700e70904039c98500e723ac0fc405d8096017602e807392ba2a2202eca7500bb1bdc02ec56d00bb0174039c98700e723ac039c04b00e70cc4039c07900e700b4039c07300ef29e403bc077011b29f4046c949011b04ac046c4e500a101de37b80778ada01de4c3819080e70a9c039c64900e71af4039c03f00e72a1c039c0b300e722d4039c24105f9017637b805d802a017653a805d805a0176025805d8a1a0176063805d950e017602e807394f201ce15380738c9201ce02b8073951201ce059807390ea01ce4f08073867608d202ec01500bb031c02eca8700bb29d402ec02d00bb1bdc02ec56d00bb2a4c02ec04b00bb143402ec26b00bb02bc02ec1ef00bb0a1402ec05d00e72a24039c95500e7147c039c05700e7149c039c07700e70c1c039c75f00e704bc2bf405d8dee01762b6805d802a017653a805d805a0176025805d8a1a0176135805d83de0176142805d815e01761a0805d818e017603c805d81820176218805d81ee0176039805d9276017602e880e80e729f4039ca8700e72a4c039c0f700e704fc039c63500e70f44039c3db00e70204039c57f00e70da4039c52700e701cc09640798dee01e600a807994ea01e60648079805a01e60608079809601e628680798c8e01e64c28079818e01e61358079868201e64408079811a01e653c807980ae01e6544807980a201e607b807985aa01e634b8079927601e64f0807983aa01e619d807986e201e64dd80798ece01e62a380798f6e01e603c8136811b0a9c046c27d06c901e60f6807985f601e60d38079863601e618483fe80af0aa402bc0e300af1524192405194ea014601680518096014628680518dee014634f80518606014607b80518682094a025c04b00a3014402bc98500af29a450d40518096014638680518552014654480518dee014603f8051802a01464c2805180f2014653c805180a2015e02b808d870a0236545808d94ea02362dc808d81aa023202bc05701a30054068c98501a30224068ca8701a32a2c063ca750b71014602b80518552014603f8051802a01464c2805180a2031e53480c78112031e54380c78b722a2a028c24900a30aa4028ca8900a30054028c6f700a30dfc028c38500a32a2c028ca7500a316e4028c7cb00a300b4028c0c900a32a1c028c0d100a3014c028c34100a302bc028c0510201012e534804a811b0324046c6f7011b0d5c046ca79011b0054046c5b9011b2a1c046c053011b01ac046ca93011b0cac046ca7d011b0304046c431011b00b4046c0af011b0aa4046c0f3011b2a24046c161011b0344046c341011b0404046c0f7011b1fd4046c635011b12f41f0404b9516012e025808d8dee02361ab808d94f20236063808d81b202360b6808d8dae0236154808d9512023636f808d82c202360b5808d815e02362b6808d818202360c8808d84820236218808d8eca023653e808d83f2023603b808d811a04260e081099436042650f8109952604264c08109898a04261a5810982b6042627281098afe042611c810986ea0426181810989ee04260a5810987f203da06cc6f701b30d5c06cca7901b3005406cc16d01b31b7c06cc16101b305ac06cc98701b3079406cc1dd01b32a2c06cc0c101b31fbc06cc43101b31d9406cc07701b3119c06cc38701b329f406cc36901b30e4406cc7e901b31fd406cc4bd01b3194406cc92301b3278406cc48700dd031e05780c78dee031e12580c7818e03663f78a8a818f01dc063c6910581012e37b804b8096031e53e80c780ee031e0638a8a80971bdc025c45700970364025c04b0213031c54540d98dee03661ab80d994f2036605780d9877a036608580d9850a1b8a025c6f7009701dc025c04b01b3093c06cc3fb1525012e37b804b877a012e3e5804b8492012e218804b8f1e012e353804b83f6012e0fe804b88ca012e057804b8096036653c80d9847a03661eb80d982b6193a063c04303c5030e15383ac81831bdc3e540a9952602a646080a9904202a617086ca80ef092403bc01500ef02a403bca8b00ef15b403bc02d00ef1f2c03bc27f00ef10c403bc78900ef) (ReplayFast.packedGroup 6 0x203c00040d193b203464f280d1888202fa064c94901932564064c3330193031c064c8c90701031e3458000801b01cc006c00d018f0e5c063c00f048103060d68072817b0c440da40b387d602ce08580b3925202ce01680b3938e02ce12780b3800202ce38080b3836a02ce2e980b3851e02ce02280b3877e02ce48680b3845602ce28580b384b60c02035ca9300d7096c03540a79042029e15780a7925a029e54380a78002029e1e780a791d6029e1dd80a782da03ca049c3bf0127096c049c255012721c4454409194ce0002032c92d00cb2a1c032c70100cb0194048c09101270d04049c36101272a2c049c25b0127054c049ca9301272974049c9df0127261c049c12b000102463808091925a0246543809180ca02460d680918072024603b808d8a060236029808d88061a82040c069007901de1f580778e0201de48c8077810201de53c807780d201de5448077864e01de0a8807792ba01de154807780ee1232040c649010323cc0004073805a2a02034c92d01ed01960168a80807f00e4350401b85520962000c0030003000400dc50d0dad00061938001880e00064948001925a000654380018072000654480018002006e350801b835a0c5a000c00100372a2400dc503003724b400dca8700370c4400dc4070037248c00dc9190037000c00dc241003700b400dc3eb0037006c01fc0b5007f1b5c01fc03f00cb15dc032c6e100cb16c4032c06500d32864034c7a500d30aec034c06900e701cc040c28d010308e4040c90d0103091c040c2f101030e3c040c35501030a0c040c2e901030d1c53c4073877e01ce0a9807384aa0e92034ca8700d302d4034c17100d31334034c4b500d312f4034ca9300d301a4039c07301030634040c1f901030d54040c0ad010302bc0b440738e6601ce15180738526179a034ca8700d30704034c4f900d30d3c034c8eb00d30b1c034c1210201006e496801b880e006e48c801b8006006e120801b805a006e01c801b87d6006e007801b898a006e1cb801b80e6006e46d801b803601a64e68069827e01a653c8069848e01a629780698a5201a62848069815a01a61e28069903601a612c8069902201a60e1806984ce01a616d8069814e18ea00dc02d0037101c00dc0030037090400dc00f0037131400dc2d300370e5c00dc9bf0037261400dc093003700e400dc3410037091c00dc0ad00370f1400dc1c3003708a400dc28d0037243400dc81b00370c7400dc50100371d443a24001951200060018001925200064968001950e000620380018072000600d80018d4200062ed8000803706b418b4003925a000e5438003854e000e53c80038552000e54480038532000e49480038622000e17d800385b2000e03f8003805a000e48c8003880e000e01c8003913a000e057800382fe000e07b800389e6000e01a80038d42000e54580038682000e0b5800380b2000e04080038bb6000e29580039036000e408800385a2000e16d800384ce000e18e800386b6000e05380039096000e36f8003873e000e286800391b6000e4a480038112000e17c80038272000e27c80038006006e034801b803602362ff808d8c7602363b7808d8eba0236169808d87120e62040c2a901032a24040c31101030a9c040ca7901030a64040c07f010302bc040c03501030904040c2a7010329e4040c2a901030204046c00f011b006c046c4c5011b13e4046c073011b0534046c13b011b14343564059854e016653c805985520166544805980fe01664968059950e0166057805989e601660b58059853201664948059862201661f58059865a0166229805985f201660d7805881030a9c040ca790103003c040c4c501030e5c040c07301030a6c040c8db01031b4431d4079869e01e605284ce80ef0d3401e4059925a01665438059854e016653c805985520166544805985320166029805981e601662a28568807319fc01cca8b007315b401cc0770073093c01cc03900b3299c02cc67b00b30cb402cc92d00b32a1c02cc92300b30cdc02cc68700b30fac02cc05900f30c9c03cc3b300f309e403cc6df00f30d5c03cc07f00f32a2403cc4c100f30ce403cc7a500f329e403cc31100f30d2c03cc6ed00f30a6403cc08900f3136c03cc4d300f318e403cc24d00f3004c07d4039951600e633f80398ada00e603b80398cf600e61968039924600e64968039866e00e634180398d0e00e61f5803992ba00e64a48039866600e621e803991b600e61e58039856200e203bc67f00ef2a2c03bc56d00ef24b403bc92300ef0cdc03bc67b00ef1a0c03bc68700ef0fac03bc07700f3143403cc95d00f3252403cc33300f310f403cc8db00f30f2c03cc2b100732a1c01cca8900730c4401cca7d0073016401cc013007301fc01cc3cd00730be401cc641007320b401cc13900730d7401cc7f5007101de53380778cfe01de33d8077943e01de13c8077898201de1a586de80e72874039cb2d143d01be0d88a8080d712d423f405d812205d2025c649026500b6545802d80ba00b6025802d92ba00b6544802d92a600b600a802d805a01ae534806b8a1a01ae37b806b818e01ae22b806b817a2a1a02ec0430059015e28e848280a30674214402d951600b6475802d80e600b6028802d802a00b6063802d950e00b653a802d818200b602e802d8d4e00b6218802d8dee)) (q (ReplayFast.packedGroup 6 0x2a0402bc19100af0fcc02bca8100af090402bc74500af02b41234047808e015e53c8056808f00b4023ca81008f011c041c2a701070904041c247010702b4041c1650259015e0238057805a015e5408057825a015e4c38190808f011c02bc45b00af00b402bca8100af093c02bc14f00af1d1402bca7900af02b402bc2a7048d011e050804780ae011e01680479502011e120804784aa011e0558047808e020e5498083896a020e30d8083836e020e11d808384ee020e071808388ca020e04180ef91da03be4c380ef925a03be1f080ef890e2772071c24101c7038c3a240a1805a028654080a191e6028600680a1930e0282055c02d01572a04055c05701570954055c241015706dc055c04701572a4c055c4b5015708ec055c27701570b04055c0ad05a1020e543808381aa020e01680839502020e02b808384aa020e12080839516020e0508083930e020e0db808394ce020e006808389b6020e26c8083810602ae03f80ab854e02ae0448a7881430904050c8eb0e89011e02380a19516028652e80a18502028654580a194ba028617180a185ce028627580a1805a028654080a184aa028612080a181aa028654480a1851a02860d380a19042028603a80a18682028625480a1950e028605080ab88ca02ae14b80ab87b602ae3a280ab81de0b12050c047014300b4050ca810143015c050c24101430954050c28f014306dc050c05b014305d4050c14b01430014050c0d501432a24050ca8b01432974050c2e301430b9c050c4eb014301d4050ca87014302d4050c7f501432084050c4a90143069c050c34101431c04050c0a101570404055c05301570ed453c40a1950e028601680a19502028612080a184aa028614680a1836e028600280a185c6028605680a1814202ae07780ab85a202ae16e80ab815603d61e880f482eb05d42a5414b805a052e3a58a8081cb20fc072c00701ad016e545805b9132069a01fc649007f189c01fc531007d011e01680479502011e02b80478482011e12a804781ca011e4c380478316011e1478047835a011e3808047800a011e2338047836e011e47580478ebe011e023805b80b6052e3fa814b834e052e1a0814b91da052e080814b950e052e029814b94f2052e153808385c6020e1728083899a020e12c808387be08ea02dc14b00b700e402dc6a100b717640d34047805a011e540804780ae011e120804784aa011e0728047930e011e0c58047836e011e475804783fa011e232804788ce011e286804781aa011e5448047800a011e171804785ca011e16880478642011e1ef8047863a011e16e80478476011e0e680478106011e25a804786d2011e0c28047950e011e188804787a2011e3fa80479516011e3f4804794ba011e3648047808e016a0c2c8ed034d039601680e59502039612080e5832203963a280e594f2039605680e5854e091a02bc26d00af015c072ca9301cb03940c2c18b030b261c0c2c185032b05bc0db4185805a0616540824082df07e40b7c1fb02df02b40b7caab02df0fcc15f40e580ae039654980e59516039652e80e585c6039617380e589d6039606a80e59512039603a80e58b460246545809194ba0246171809185ce0246275809184da0246002809185ca0246255809187aa0246197809180ea02461a0809191320246056809194f20246543809180a614fa02bc02d00af2a0402bc24100af0b8c02bc2e500af0f5402bc0ad00af1d1402bc98700af04b402bc02d00af2a0402bca8b00af0b9402bc2e300af0f5402bc0ad00af090402bc1b700af061402bc26d00af0cbc02bca7900af1d1402bc1fd00af0dcc02bc70100af05bc02bc39500af15fc02bc98700af119c02bca6700af2a2c02bc02d00af2a0402bc26100af001402bc05701230d04048c8ed01232a1c048c09101cb03940cac7f50329015e545805785c6015e1738057834e015e02b881a834f2a2c0d3ca5d0955038e05680e39556038a0cac0530201038615380e08317294c006417d805a05f612a817d848a0a3a0bac64910c5038613682be813f014c04fc09f01c105c64c2800c82cb261c3a240d5836e035601680d59502035612080d586e603564ae80d58552035606a83d282ab00b40aac24502ab06dc0aac37302ab0354123414f88b606420a6c0390d41052e34b814b8bb2143a0a1c707021104ee543813b881e0fb209cc02d051d04de1b3813791da04de1978137803604de1dc8a7882672a04099c245034104be4c28d36825b0034479412794ae287a08dc6a1023700e4395410f80721a82085c701021706b41b74109930a1cca068c70101a31bdc25640c98ea603263ad80c991ea37ba006ca1b001b042c006c50d001b0034064c2cd019300b4064c10901930324068c10f0481032606480d18da6034654580d1913203464f280d18456034608d825081930424064c95301930e5c064c50d019300b4064c11501932a2c064c89901930394064c0d10193100406440e981d20b42089c2a302270a4c089c51d0227142c40d410f872e003a085c4a90217147c085ca8902170c44085ca8b02172a1c085c893102104260168a8081ef02b407bc0af01c70fcc13240d99502036612081f081ab1c0406ac1850dad03061558392801b01cc006c0c1001b1c04006ca1b001b2a2c006c00d01ab226406ac0c901ab034406ac91901ab) (ReplayFast.packedGroup 6 0x28654080a18482028623c828c813f24141fe4099805a02665408099849e026622d8099842a144204bc955028902461228091805a2a02045c2a7011719240e24087848a06ea039c29300e70c24039c50b07cd017615383c8808f191c0844035855200d60bf8a88803f103c044401d8456142a008c011003b00b454040119516004600f801180220076543801d80ea0076171801d85ce007628e801d808e0076476801d82e2007600e8035952600d6496803582ce01aa008c0470023007c008c1710023004401ac26d006b0b8c01ac2e5006b017401ac701006b191c01ac3d5006b0c6c01ac0e3006b01cc01ac0ad006b29e401ac053006b261401ac033006b000c01ac035010f0d04043c36113b10176023805d803e01760b8805d80ba021e127813880bb011c02ec01f00bb05c402ec26100bb2a4c00ec05d003b2a2c00ec011003b09b400ec047003b001400ec0e3003b01cc00eca79003b027c00eca87003b011c00ec01d010f02844c2401d808e0076008801d80e6007653c801d84da0076071801d81aa0076544801d800a007600e80879126021e4968087803e021e4c28087815e021e127808793b2021e2e98087810a021e49b810680e709f4070405d85c60176173805d95160176275805d803a017600f805d80220176136805d81aa0176544805d85ca0176486805d810601761ea805d865e017640d805d8122017603f805d950e0176056805d94f201761a0805d870a0176152805d853a0176029805d8c3e017604380f4806b035401aca89006b001401ac101006b1fd401ac3850571007e5338a8a803b00b45404011802200760168a808023011c008c011003b29e400ec27d003b0a9c1234011808e0046008801d84fa0076153824680230954008c0ab00230914008c14f00232a2c008c12d002300b4008c0d500232a24008c00500230b8c008c2e70023004400ec341003b224c00ecb27003b03fc00eca87003b051c00ec299003b00d400eca93003b13ac00ec821003b12a400ec2c5003b15cc00ec181003b007400fc4bb003f007c02ec0ad00bb02c402ec63f00bb037c02ec2d100bb046402ec05d00e70f6c1b4405d84aa01760e3805d85ba01760458222803f12ec00fc0d5003f2a2400fc299003f001400fc2e3003f0b9400fc101003f1fd400fc385003f0a7400fc2b7003f0da400fc4c9003f071c00fc28f003f1ab400fc623003f007c02ec0a300bb01fc02ec72500bb096402ec097047d007612a801d81560076122801d95160076008801d912600761a0801d81aa0076544801d950e007614c801d825a0076593801d85c60076173801d806a0076549801d89d60076410801d89520076162801d8ae600760c0801d800a00760a7801d81fe00760a0801d91d60076080801d8fea0076065801d870a007614e801d803a017613b805d921a017603f805d81e6017630d80ee803b1c4400ec239003b0da400ec197003900d606a8035951200d65458035802200d64498035950e00d614c8035800a00d60a78035825a00d61a0803581fe00d6593803591d600d60558035848a00d60168035834200d625a8035828200d6543803584aa00d60a78035951600d606a8035951200d6002803585c600d61738035820200d63fa8035819600d61c28035853a00d601a805d89d60176410805d89520176162805d8ae601760c0805d80ba01ce13b8073921a01ce03f807381e601ce30d80f480bb1c4402ec23900bb0da402ec097003900d6543803581aa00d65448035815600d6002803584aa00d61228035829e00d608080358fea00d61c28035853a00d625a8035808e00d6171803585ca00d601a805d868a017612c805d895201761ef805d858a017611d805d8472017602e80738416122201aca87006b035401aca89006b02ac01ac005006b095401ac245006b053c01ac101006b1fd401ac385006b0a7401ac4b5006b01fc01ac0f3006b186c07a4011815600461228011951600460968011805a00460398011808e004606a801195120046002801185c60046172801185ce00460d380119526004625a801189fa00460d08011828e00460a0801182ca0046056801182ea004640d80119022004628e801181fa0046101801189520046148801180fe00462438011813200464ed801187d600464968011950e004614c8011858a004601a80118596004600884f882eb2a2c5334165815605960d381659526059625a8165848a059612a816585c60596172816585a205961ef8165836e08ea0a7ca8b029f011c0a7c899029f038c0a7c31d029f299c40d412d815604b6122812d84aa04b6023812d805a04b649b812d8e020a3a07aca8901eb2a1c07ac31101df15cc077c1a508e1038e01882d08157011c055c98501570034055ca67151501ce023807380e602ae05580e382fa038e4c280a0815700b4540408391da069a039c07301071c04041c0830157011c055c647015706b4055c04701570354055ca8901570b8c055c2e701572614055c117015729e4055ca8b0157299c055ca270157240c055c94901572564055c35301571c5405f40a191e60032041c04701070354041ca8901070014041c32101070c54041c0830143045c050c2d1014329e4050c0ad014300c4050c0850143013c050ca870143282c03a4083808e020e5458083930a020e533800c80af))) (q (q (ReplayFast.packedGroup 6 0x29e401ec089007b022c01ec099007b070c01ec03b007b0b4401ec45b007b015401ec015007b0f8c01ec361007b014c01ec8f7007b12bc01ec487007b027c01eca7d007b16cc01ec03d01630294058c69f01630754058c0b1017f052c05fc1e9017f02fc068c7af01a30bd4065ca8b01972974065c135019719e41dc40bf94fa02fe54580bf94ba02fe11880bf86c602fe12f80bf817e032e40580cb8412032e48180cb84ba032e09a8a88817f2a2c05fca5d017f175c05fc88d048502c653e80b18cda02c624380b1811602c654580b180aa02c652e80b1802a02c654080b1851e02c619a80b1877e02c627780b1920602c611880b186c602c618080b1951202c628580b18bfa02c62f380b184be02c609a80b193ca02c641c80b19312081a052ca81014b1c04052c67d014b0a3c052c3bf0ea900f653e803d811600f6545803d80aa00f652e803d802a00f6540803d8d2e00f6430803d90fa00f637c803d851e00f619a803d877e00f6481803d86c600f6544803d84be00f609a803d855200f6384803d83d600f204fc08b013f00bc04fc45b013f005404fc3e3013f0d8404fc4af013f01b404fca79013f022404fc8f7013f02bc04fc099013f081404fc20b013f0a3c04fc04f013f1c0404fc09f0d2d028e0f486dc8113022c044c45b041d01b615382468077028c01dc08b007700bc01dc45b00772a2c01dc0550077297401dc50d007700ec036c24700db01fc036c2a700db0b64036c2fb00db1b4c036ca7900db23ac036c88f00db01b4044c679011301d4044c8c501130974044ca7d0e8901b6045806d805e01b653c806d813201b6544806d88b601b6543806d87c601b6188806d811201b614c806d80a601b6055806d870a01b607d806c81471b54123406d94f201b61a7806d814a01b2017ca8b005f0154017ca5d005f00dc017c0b1005f12ac017c03b005f2a24017c08b005f0054017ca81005f116c017c985005f103c017c117005f0b44017c247005f206c017c811005f04c4017ca79005f0764017c07f005f0bec017c2db005f2314017c8bb005f02ac017c415005f02fc017c46b005f011c017c9e5005f072c017c257005f121c017c99d005f0d44017ca7d005f0de4017c7f3005f1fd4017c173005f0304017c21b005f09ec017c2f9005f028c017c10d005f21f4017c8eb005f240c017c161005d02fe54580bf80aa02fe52e80bf807602fe54480bf822e02fe53c80bf8842240a058ca8b016300ec058ca890163224c058c1170163240c53c40ab951202ae15680ab86fe0bda051c673014719a454b4055951601565338055815601564c28055811601565498055802a0156540805582660156380805584b6015625a805595160156323805580020156058805594fa015605f80558022015623b8055836e01563108055944e0156089805580aa028e06580a3814603460c480d18c0a034600380ec81630054058c08b01632a4c058ca81016304cc058c1ad0163022c058ca9301630054058ca810163096c058c13301631c04058c0ab0163191c058c001016302c4068c98501a3289c068c0cb01a31fc4068c00701a30054068ca9301a32a04068c13301a31c04068c25b01a312d4068c45b01a30cb4068c5d101a31014068c4df01a30aa4068c77901a32a24068c2ad01a30e14068c10501a3067c068c1990705032e00a80cb9502032e1a5840481631c04058c1ad01632564058c9490fe102ae04580ab952602ae00a80ab826602ae38080ab88b602ae02b80ab94fa02ae05580b18162032e4ac80cb9292032e19980cb89ca032e063813c81630054058c08b01632a4c058c45b01632a04058c13301631c04058c25b016312d4058c3f5016306fc058c1c1016323ac058c57501630fdc058c3b101630c9c058ca7901632a24058c16b01630f84058c473016311d4058c427049902ae00a80ab811602ae54980ab950202ae0d68132814703a4051c143014702fc513408b9516022e00a808b94ce022e0b8808b801a022e4c3808b939e022e4e8808b9306022e021808b91d6022e04580a383f2028e1fb80a38142028e54980a39502028e0db80a380de028e53e80a38e02028e43080a38d3e028e19380a38cda028e32f80a39512028e46d80a3920a028e0d4800e8143070c050ca8b01432044050c81b01430b6c050c00d01432314050c8bb014322cc050c31301430574050c2d901430bec050c1b7014329f4050c7090ead022e00a808b9502090201bca8b006f005401bc0370117299c045c5790117010c0064037951600de5338037814600de0508037802a00de5408037951600de120803781a200de06c80378a2600de1468037952600de1df8037815600de0458037930e00de0b7803785a200de0e18037845200de0568037816200de1b18037806e032e2e7800e8163054c058c3bf016308bc058c2ef016313ac0e4408b802a022e540808b8142022e051808b81a2022e06c808b8a26022e120808b851a022e055808b82a6022e545808b93ca022e0f7808b94f2022e153808b811602c61c682be8157054c055c3bf01572a4c055c24101572a2c055c301015708c4055c50b01572794055c0ab0163260c0e740ab94fa02ae4f280ab930e02ae50680ab852a0fd2051c01501472a04051c9cf0147274c051c00d0147093c051c2890147019414640a1802a) (ReplayFast.packedGroup 6 0x16e496813a80a3005447f404794ba011e00a804780e6011a011c0150047121c011c02300a307cc028c98500a32784028cb2713b9008e057802382c2008e0b5802380460146028805b80a6016e543805b91da016a011c163004705b4011c48700470054011c02300c7299c4ed40239512008e0318023890e008e00a80239102008e593802393c2008e14d8023805a008e00a802393c2008e53e80238552008e19380239432008e00d80238626008e1e780238422008e05280238046019e0f480678586019e41780678e1221f2031c2a900c70044031c05b00c708ac285405b890e016e00a805b94ce276a028c48700a30054028c05100b7299c4ed4051890e014600a8051868201464498051913201465938051950e0146080805193c201460918051930a014602d805186d201460bd805080b702d402dc07b00b70d3c02dc30d00b719dc02dc0670201015647b869e809f1ebc28d40419e46005201ec4670f5500ee5338170806f00b46d7402f805a2a02015c983031500a6533802980860032012ca5302e1005e048819a802b022c00ac015002f00b400bc24f15010056045801588b6005600a8017802e009653c8025854e091a00ac017002b29e400aca8b002b015400aca5d002b0054012c9d7004b12ac1e14017802e00965448025802a00960348025802a00964e48025939e0096545802580aa009652e80258b4e0f7200bca8b002f015400bca5d002f22ac00bca87002f0d8400bc0af002f022c00bca8b002f015400bca5d002f005400bc3eb002f12bc00bc9d7002f204400bc4a9002f22ac00bc2a9002f206c00bc8bb002f03f400bc1f3002f1dcc00bc16d0079005604580159516005602a801594ba005600a80179502005e0128017815a005e22d8017802e00a61518029806200a613e8029852600a653c8029848600a62f3802989d600a62548029868200a644980298a1600a65438029920600a6002802987c600a6027802980a600a61838029951200a62578029859e00a609b8029824600a61628029803600a60ce8029853e00a6190802983ea00a61a780298c8a018a00bc08b002f116c00bc025002f02b400bca8b002f015400bca5d002f005400bca81002f00dc00bc1f3002f05b400bc02f002f29e400bc88f002f05ac00bc03b002f032c00bc05b002f23b400bc421002f052400bc075002f204400bca89002f231400bc8bb002f12a400bc84d002f20f400bc041002f00a400bc499002f128400bc359002f039c00bc525002f114c00bc1b5002f09ec00bc01700572674015c25d0057169c015c2d90625005e00b802b820600ae03d834e8053022c014ca8b00530154014ca5d00530054014c05b005323b4014c811005312a4014c42100532134014c025005302b4014c45b005307cc014c1f90053070c014c02f005329e4014c88f005300ec014c15f00530524014ca8900530104014c773005305b4014c16b005301c4014c7dd005301ec014c0290057113c015c70100570024015c06d005729f4015c0850057004c0804029950200a621c8029835e00a61478029877e00a6014802b818a0402014c02b005300a417c4071811601c602a807191da01c60a48071951201c622d8071895e01c62298071836a01c60c180718e9a01c61b48071855a01c60048071817601c653e806d84c621ba02dc05500b7009402dca8b00b7297402dc0ad00b7022c02dc45b00b700bc02dca7900b707cc02dc16d00b71dcc02dca8700b7240c02dc3e300b70d8402dca8900b712bc02dc03d00b712a4192403d859e00f60ce803d884e00f61a4803d836a0c9a01dc02f007729e401dc08b0077116c01dc025007702b401dca8b0077015401dca5d0077001401dc05b0077020c01dc4ab007722cc01dca8700770d0401dc8210077014c01dc3e30077013c01dc4a900770b1401dc4af0077048c01dc29f00f100be012802f815a00be045802f88b600be545802f80aa00be52e802f8ee600be1e1802f854e00be041802f895600be459802f950e00be1a0802f904200be1f1802f895200be257802f805e00ee01d803d8e0202da01dc08b0077116c01dca8b0077015401dca5d0077005401dca810077009401dc0ad00770f0c01dc005007707cc01dc16d0077020c01dc4ab00770d0401dc8b30077208401dc4a900770a9c01dc02f007700ec01ec327151100ee22d803b950e00ee1f1803b895e00ee207803b816a00ee235803b836a00ee0c6803b8d2e00ee08c803b8a0605e2017ca8b005f2974017c4ab005f22cc017c821005f2744017c979011d00960458025805e009622d80259516009602a802594ba009600a80259502009601b802580da009653c80258132009601e8025950e00964768025884200960a480258cf2009603a8025902200965448025918a00960a08025828e00960578025895200964268025882a00960f980258ee6009601d80258e02009637a8025851e0096112802583a2009608680258b8a009617a8025825200961b6802585f2009620c8025804a01c61138070807700f401dca8700772a2c01dc0550077297401dc08b007723b401dc811007720f401dc02f0077116c01dc06d007729e401dc089007723dc01dc0750077231401dc6790077026401dc03b013f0b4404fc09f01470974051ca7d036d027e16c80a2807b00bc01ec06d007b)) (q (ReplayFast.packedGroup 6 0x6cc0174097835600ba049c147005d02060a0802e80ef0904017406784aa00ba00ec02d051d0026016828c800f2a2c003c0bf000f0074003c009000f102c003c067000f001c03bc5490649001e0168007805e001e0338007806a001e5458007803a001e00480078816001e0038077817e01de054807794fa01de048807780ee02064c38081930a02065078081915602065438081860e020653c80818c9202061478081834202060a980818dda020654980818126020604080978cbe06e2033c01d00cf0024033c40b00cf02fc033c70100cf1194033c32700cf22ac033c92500cf05b4150401d805e007605f801d806a0076054801d94fa0076154801d8122007600e80678e02019e06d80678fca019e19180679232019e4d180678cda019e0858067916a019e00a80678d3e019e53c8067930e019e0b68067815e092a00ec02f003b2a2c00ec2a9003b04e400ec25b003b054c00eca93003b0c6c00ec3c7003b08ac00ec50b003b027400ec2ef01150026004801d80ce0076380801c80cf248c033c0bf00cf260403b401d801200763258326801300bc004c0bf00132a2c004c0a9001329f4004c01d00132674004c06700130144004c09f0013261c004c985001304ac004c009012f234404bc093012f139404bc097014b1c041934097805a025e01780978122025e0d0809782ae0a3a049c02d012700bc049c03501272a2c049c0a9012702fc049c09f012704ac049c88101272234049c09101271a7c049c87d01271c04049c0a501270684049c28f0127070c049c3bf012707e4049c09b012702b41684009805a00260178009806a002654580098152002653e8009817e00264ce8009813e00260288009930e00260958009911a002604880098012024e34f80938e02024e049828e801300b4004c02f001302fc004ca8b001322bc004c0a9001329f4004c99d0013027c004c88100132234004c0910013002404bc701012f1be404bc28f012f04d404bc821012f0efc04bc709012f13ac04bc22f074d00260178009806a0026054800994fa002627280098cda002607880098cd6002605f8009951600264578009933a002604f800980a200264c38009825600262d9800981220026004809794f2025e0668097826a081a004c009012f2a2c04bc893012f2a1c04bc341012f261404bc2a9012f02bc04bc395012f155c04bc6dd012f0da404bc135012f2a5c04bc34d012f0f4404bc13f03ed020637d8081906e020634f80818cbe025a033c0a900cf29f4033ca8b00cf02fc033c01d00cf2674033c2a900cf019c040c1a70103206c040c08b010322ec1894067817e006e1a0801b925a006e543801b8072006e48c801b87d6006e545801b8552006e115801b8036019e1f780678a16019e2548067863e019e05980678d12019e3248067891a019e044806794f2019e4a58080803b0074033c02f00cf00b4033c09100cf2a4c033c25b051d0076017801d81220076545801d9526007612d801d896a007605f801d85520076380801d82a20076115801d803600760ad801d80ce007611e801d84720076082801d837e007617f801d86f200762bf801d86a2007600e80c589ee031645f881a80c7031c03140bf94ce2a2a05dc10f0d2d02de0a686968163267404540a9805e02a615480a992ba055204dc0b1152501de0178077805a01de0488077802a01de0a9828e80bf267404f4035805a00d60178035806a017e545805f8122017e054805f80be01de5448077855201de40d8077835a01de0d08077851e01de0be8077952601de1df807782a601de0d38077816e01de4c38077930a01de04f8077825601de1078077807201de34a807794f201de3a78077878608ca02fc02f00bf024402fc07700bf2a4c02fc0b700bf017c04dc99d0137027c04dc1ad00b5017e017805f805a017e4c2805f930e017e53e805f84aa017e139805f80be026e0c7809a816f00b405bc02f016f024405bc0b701770a3c05dc153011502de0d6802e80ef00b403bc02f00ef024403bc25b0df900d60168035805e00d60488035806a01de549807784b61bf202fca7d00bf261c02fc98500bf09cc02fc74500bf061c02fc1db00bf037c1104035816e00d65458035964600d6543803580be00d61a08035806a01de03b80bb8d1a02ee34980bb865a152201acb23006b2a1c01acb27006b00d405dc01d0177004405dca7d0177010c02840b7951602de05480b7902202de01680b7805e02de54580b7812202de59380b7911a02de05b80bb807202ee4e380bb835a02ee14780938126208205bc02d016f00bc05bc091016f02dc05dca930177096c37e40b7805a02de01780b7951602de44980b7950e02de44680b7964e02de04880b7835a02de0be80b7851e02de53e80b782a602de02880b7930e02de4c280b7825602de10780b7904202de01a80b7812602de27580b78d0a0df2058c231061502a601680a9812202a608880a994ba0862051c02f014709040bb4015802a278204fc01513b5026600a89e2811f00544ec408d802a2772045c01513bd022602f808c810b02a4545401f803e2a2201ec3850079020e15380f2801700dc005c747001501ee21283a880f300dc1d04075806e0e72039ca6700e7261c0064071849e00ba036c4c5143d019e017806784b6019e2618067823e08e2031c6470235) (q (ReplayFast.packedGroup 6 0xe00b800380b6000e05a800388a6000e0228003836a000e27c800380ca000e04b8003813a000e1bd80038112000e05d8003800600a609f8029858a00a60bc8029817e00a653c8029818200a605c8029856a00a60408029903600a62eb8029810a00a6255802986ee00a6297802987e200a654a8029918a00a600e802985a200a61ad802983ce00a608e80298f520252013c985004f261c013c077004f29f4013c8eb0e89006654980198316006652e80198162006653e801981c60066380801980ee006653e8019836e006602580198002023a005ca9300172974005c89300172a1c005c00b0033062c00cc00700332a2400cc019004f1194013c027005329f4014c06b00530144014c3eb0053248c014c0e900530c44014c1b50053114c014c82b00531b24014c8d1014d009e54980278016009e0c580279126009e00380278032009e00880278a16009e07480219512008654380218622008626d80218456008603f8021854e00863118a78803b2a1c00ec311003b04fc00eca79003b0a9c00ec377003b05a400ec237032500665498019801600664498019950e0066440801994ba006603b801991ee006600c801d803a008653e802180220086285802186120086399802184ae0b4200eca93003b062c00ec007003b2a2400ec035003b01ac00ec051003b0fac00ec063003b03a405e4019952600660058019831600664498019950e006644c8019800e00665448019816a00661a0801994ba006603b8019803200760fc801d8e8a00760e1801d94fa00764ce801d80d60076028801d87d6007601c801d81d20076188801d802e00760da801d811200763a8801d861e040200cc077003323dc00cca930033002c00cc18b0033001c00cca89003300d400cc89300332a1c00cc88d00330d0400cca5d003302b400cc0af003329e400cc2a7003300b400cca7d0033267400cc06b0033014400cc3eb003300e400cc0e900330c4400cc1b5003305a400cc461003302dc00cc7ad00331ebc00cc2d10033021400cc529003314bc3e7400b80ee002e4c3800b930a002e005801994fa00664758744801701dc005c98700172614005c00b003323ac3a2400b99ca002e010800b8032002e097800b9a8e002e005801d911a0076440801d8566007603d801d804e007666d801d875e00766a1801d8e2e007603c801d819200764c2801d930e007644c801d912600766fc801d950e0076604801d8682007603b801d82b20076549801d9a9e0076375801d80ea007600e802994f200a6057802981ce00a6107802980a600a61258029996a00a6080802982d600a601f8029886e00a601b80298052010679b804189d2010609380419302010602080499dfa01264ae804981a6012654480499c4a012602483a28053261c014c98500532a1c014c053005301dc014c00700532a24014c0b500530a64014c04500530484164401d80ee0076549801d80ae0076062801d8f5e007600e8029806a00a200ec0bf003b0a9c00ec987003b23dc00ec9c1003b273400ec881003b2a4c00eca5d003b032c00ec085003b0c4c00ec01d00b309d402cc70100b3033402cc52f04b9015e44680579102015e549805794fa015e4ce805794ba015e04d832e80ab26140474045802e0632021c50d0087011436b400f80da003a01fc07b007f19bc01fcca7007f32f401fccd7007f0eac01fcd3f007f163401fc125007f01846a7402f801200be017803f930e00fe006803f94ce2a2a017c077005f0024017ca8b005f299c017c899005f0034017c983005f0dac017ca79005f010c017c81b005f00fc017c287005f0c64017c64d005f179c017c51d005f05ac017c161005f2a4c017c57f005f00bc02ac4f500ab007402ac48700ab1c0402ac001013d00fe545803f913200fe004803f94ce00fe408803f903600fe16d803f801a00fe4c1803f848e00fe168803f876e00fe16c803f84ce00fe2f0803f91ee00fe29c803f807e015637a805580aa015e1e082bc80870024021ca8b0087299c021c043001900fe34780c680631c040764009951600260048031930a00c644c8031812200c6018803f8e0200fe077801c80630024018ca8b006300c401fc247007f191c01fc985007f016407840099516002644c800981d2002602b8009801200fe052803f952600fe52e803f80ca194a004c057001324b4004c3eb001300d4004c0910013037c004c009007f1c0401fc0f9007f001c01fc03f010f2a24043c13f14f1015e545805794ce015e54580579132015e01a80578122015e04f80578f22015e047805781c2015e40880579036015e254805780ae021e53c808781be021e380803e80af0c1402bc48700af03a402bc0db00af29f402bc99d00af2a4c02bc057010f021c067c8b7019f260c067c28b019f04a4067c0cf01bb001c06ec0dd0a4103c644c80f194ce023a077c00701df0384077ca8901df016c04640ed818a0072074c40f01d3001c54440e7837e039e0b081fa80d724a4035ca5b00a100be12d802e80af01ac017402d805a015a043c087005d038e0be802e81c3054c017406f805a01ba06fc02d051d036e0c8802e81b3096c01740d5805a0452068c12b005d00de01b839a819b218401740cb921a00ba062c3bf005d02fe016828c815300b437e400f805a003a020c0410e91029612d802e813b) (ReplayFast.packedGroup 6 0xa00060048001925a00065438001925200061f58001951600060058001800e0006074800195120006188800188a60006001800194ce0002001c00b000701c4001c003001b05b4006c8f7001b191c006c04b001b078403e400980060026380806e800b0014004c00300131c040374005801600160048005806600164c38005951600160018005899a0016533800591d600163c88005802a00164498005890e00165438005801a00160b680058106001611580058a160016002800f81b2003e03e800f8c5e138a006ca8b001b002c006c009001b299c006c791001b224c006ca87001b261c006c015001b136c006c327001b003c006c69f001b0cec006c00d002301fc008c2a70023007c53c400d846a1b5a004ca8b0013002c004c071001323dc004ca670013003c004c69f00130024006c6d7001b08d4006ca19001b0cec00a400980160026038800991ee00261938009801e0026009800995160026475800994ce002602180098006002603f8009854e002653c800980460026008800982c200260b58009801200360068017811e005e40d80179432005e51d80178352005e05283e0801329e4004ca8900132a2c004c00b0013002400bc071002f0d0400bc893002f040400bc03d002f2a1c00bc311002f0a6400bc0ab002f03ac2b9401195160046005801180e20046041801183e60046543801191260152007c00b0069003604f800d965a0232005c00b001b00ec545400b9516002e017800b94ce002e006800b930e002e068800b9302002e001800b814a002e03b800b801e002e4a4800b91d6002e3a2800b8152002e53e800b80de002e272800b8e02002e000869e80072a4c001c00300171314005ca8b00172974005c00b002300ac008c025002301cc008c07700230354008c89900230284008c8eb03f1002e549800b9516002e52e800b8006002e0058011903600465158011941e022a005c011001724b4005ca8700172a2c005ca9300172974005c00b002f005c00cca8900330c4405940179516005e549801794ba006a008ca9300232a2c008ca5d0023000c008c01700232204008c88d00230064008c051002329f4008c011003b0074010c30900432844010c343008d0076005801d9516007600b801d9526007652e801d80320076028801d94fa0076008801d8a16007600e8021808600864498021800e0086010802c803b1c040714019941e000a00bc003002f2a2c00bca0f0031002e324800b94f2002e038800b91ee002e4c3800b8096002e549800b9516002e52e800b800e002e0db800b9512002e53e800b8162002e028800b868201a2001c02700072a4c001c00b00071ad4001ca8b00072974001c07700073334001c01700070094001c003003b226400ec0d5003b08b400ec8eb03f1005e0058017806a005e013801781a2005e54980179516005e00b801d9512007652e801d999a0076667801d8d760076357801d89820076014801d933a007602f801d86820076449801d803a00c601b8031810a00c201bca87006f1be401bc697006f1a7c01bc52f006f19b401bca79006f039401bc3d1027d00c60058031951600c6549803194ba00c64ce8031806e00c66668031999e00c635d80318d5e00c6260803180be00c64468031804e00c6068803180ee00c635c80318e1200c612e80318062118201bca93006f2314027402994fa0076008801d804e0076005801d8d6a0076068801d95260076545801d802e0076544801d800600761a0801d91020076449801d8a160076543801d803a00a61e8802987b6035a013ca93004f002c013ca8b004f2974013cccd004f333c013c6af004f0664013c987004f01cc013c465004f1204013c323004f236c513400b9516002e00580279526009e5458027802e009e52e8027804e00a64408029911a00a6014803794fa00de4ce80378f4600de23080378a3600de3a080378cd600de3328037918200de4628037845e0bd2014ca890053224c014ca8700530c44014c36700532234014c88100532a4c014ca5d005301dc014c011005306dc014c0c3005303dc014ca79005309c4014c25900530f14014c329005301fc014c18b0053036c014c4db0c45009e54980279516009e52e80278052009e013881a80532a4c014ca8b00532974014c077005329f4014c05f005302c4014c0390053261c014c98500530134014c1c300531dc40b740279526009e54580279176009e02e802794f2009e0988027836e009e03380279526009e545802794ba009e03b80278096009e0138029800200a638080de804f01dc013c067004f02fc013c093004f06dc013ca93004f2a2c013c017004f2a24013ca5d004f017c013c055004f009c014c0db0053062c014c0990053119c014c0e90053121c014c13900531504014c21d0053025c014c37f0345002e6bc800b8016000e54980038006005e003801792ba049a001ca9300070064001c02700072674001ca5d0007027c001c987000701dc001c8f70007000c00bc02b002f049c00bc001002f1b4c00bc22b0bcd000e00c8003930e000e4c280038146000e03b800391ee000e5498003804e000e4ce800394ba000e04f8003925a000e54380039512000e18880038072000e494800387d6000e01a800381d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000010000000110022010000000100020001000000000920100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000010000000110022010000000100020001000000000920100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000010000000110022010000000100020001000000000920100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 53, 56, 59, 96, 113, 128, 160, 169, 173, 184, 188, 220, 249, 253] 0x2200000010000000110022010000000100020001000000000920100002000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

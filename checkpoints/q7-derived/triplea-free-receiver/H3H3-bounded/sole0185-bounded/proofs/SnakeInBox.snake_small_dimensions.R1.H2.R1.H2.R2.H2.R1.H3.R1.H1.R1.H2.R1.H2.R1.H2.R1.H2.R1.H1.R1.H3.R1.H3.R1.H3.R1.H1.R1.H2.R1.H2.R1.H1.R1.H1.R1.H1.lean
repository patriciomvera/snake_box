import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13a25442815) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b23244c859)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x6a0940a805)) (.fork (leaf 0x1d22c454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x1de1fc3786b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1422744c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394648a9)) (.fork (leaf 0x14e25c47887) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x2023e4708d9)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xda1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xa213424845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f4788c1)) (.fork (leaf 0x15229442825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1fa3b46686d)) (.fork (leaf 0x15a2744680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb956b2d4)) (.fork (leaf 0x16e2cc53837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13623c4688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11a884)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d2344648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1de39c718c7)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15229444885)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23846c8d7)) (.fork (leaf 0x106a0b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x73)) (.fork (leaf 0x1ce2a453887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbe57523a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1ae2644b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x105147) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc28831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c230450891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1111e9)) (.fork (leaf 0x1922a444885) (leaf 0x132834))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb0559232)) (.fork (leaf 0x10d1b3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1a626c4a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (.fork (leaf 0x1ee2dc53837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xf21c434849) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422644a819) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15229c14827)) (.fork (leaf 0x1131ab) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c234464891)) (.fork (leaf 0xfa1e43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a24446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb6d662ca)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1c236450899)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1f21e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d22c4548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16a2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5d83f)) (.fork (leaf 0xea1b432863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1f5)) (.fork (leaf 0x13225c49817) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc36831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c22844e821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15224444885) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2cc49833) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf21a42c849)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10613f) (leaf 0x42004)) (.fork (leaf 0x1ca2b452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1622844888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11c888)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13225c44819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x820f41081d)) (.fork (leaf 0x1d62b45582b) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2384688cf)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1962ac4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb4d622c2)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18a25446885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a31446885)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc76871)) (.fork (leaf 0x13a25449885) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc057923a)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322540c815)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x180efa2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11519b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14621c42883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x19a32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d46c879)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1121d1)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15a2a452825) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb7d68236)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14e23c44887) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1762d459893) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23846c859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3205404805)) (.fork (leaf 0x1d22a453829) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225442815) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10615f) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2d44a885) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb21240c809)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a2334658c5)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1c23045089d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444887) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023e4788e9)) (.fork (leaf 0x16e2cc51893) (leaf 0x179eec2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a31442845)) (.fork (leaf 0xf61bc35863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x19231c24847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1b634c49853)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1422444788d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xba56d2d8)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21a433849) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb4561234)) (.fork (leaf 0x1ea2d452835) (leaf 0x1847012aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1d2364688c9)) (.fork (leaf 0x10a16d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x11a22442805) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a25446885)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc3a869) (leaf 0x12a824))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x7c078)) (.fork (leaf 0x1ce2a453827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x13225449885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10915d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e25c49817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb214424847) (leaf 0x3205c0a813)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b434831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15226448889) (leaf 0x108609264))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb155b2b4)) (.fork (leaf 0x1161b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1b43584d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23643c859)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x129822))) (.fork (.fork (leaf 0x820f418821) (leaf 0x60040)) (.fork (leaf 0x15229c51827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbc5712e0)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21e438869) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13225444819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e234464851)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b886)) (.fork (leaf 0x17e2dc598a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105209411822042882) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622b4548a5)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1c236464859)) (.fork (leaf 0x1f21e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1201c02803)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16a2644a885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc257d23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda19431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c230450899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a454869)) (.fork (leaf 0x19226444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x119802)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19e32463847)) (.fork (leaf 0xf61ac3182b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da394718c5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe21b42884d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d452885) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a22c44888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbb56f238)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1822c450841)) (.fork (leaf 0xe21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1422644a889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfa1741e81d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15229451885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xb5d642c6)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e2304588a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a25449885) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6785f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e21c434831) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb355f2bc)) (.fork (leaf 0x16a2cc4a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d2344648c7)) (.fork (leaf 0x1da1f43886d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744d88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c718a7)) (.fork (leaf 0x14621441803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e46c879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x820fc1e83b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb85692d0)) (.fork (leaf 0x16e2cc53897) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x19a32c4584b)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12e23c43883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1a2334648c5)) (.fork (leaf 0x16a2cc51893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11221404805)) (.fork (leaf 0x15229444829) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744a885) (leaf 0x1378be))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e21c07807)) (.fork (leaf 0x1d22c454829) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1131cb)) (.fork (leaf 0x1de1fc37867) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1c22844e891) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15222443885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1ae34c49853)) (.fork (leaf 0xea1942a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf21c434867) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c4a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x14226410819)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x15623c4688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb3d60234)) (.fork (leaf 0x16a2944a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c718a7)) (.fork (leaf 0x12a23444885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x19231444885)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1c23646b899)) (.fork (leaf 0x10c177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3)) (.fork (leaf 0x15229c43827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x114621440))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbed7623a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16e25c49887) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212423845) (leaf 0x19e23c2780f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c230450821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15222442809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1141b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ae32463847)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x17626c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e2bc5588f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x5d03a)) (.fork (leaf 0x15229c51887) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbc571238)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21c434829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1b22644a889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x202384688a1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe21a418829)) (.fork (leaf 0x1622b45588d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1c234464851)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x202384608a1)) (.fork (leaf 0x16e2d459893) (leaf 0x1736df5bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622a453829) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a2644a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1822fc5b8af)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xba1340e80d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e21c43786d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1c22844c891) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23a464869)) (.fork (leaf 0x15226444885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1762cc51893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x19a32c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4c018)) (.fork (leaf 0x15a29442825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a22844888f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbad6e238)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1b22644b819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c688a1)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac5182b) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb55632c4)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a2544681d) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3105209411822042804) (leaf 0x130830))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d232454889)) (.fork (leaf 0x1822c456831) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc34859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc74871)) (.fork (leaf 0x16a2744a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16e25c43817) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19216424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d459895) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c42883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ce38c33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x64048)) (.fork (leaf 0x16e2a453887) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e474879)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a2a452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb8569236)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1c23045089f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762d459833) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1c23644c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x9211404805)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815f) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xd219431825) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc36851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1922a444887) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16e2cc51833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca35462885)) (.fork (leaf 0xde1ac3184b) (leaf 0x123816))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21a428849)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x108175) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a22444788d) (leaf 0x10f617268))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11c808)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a02402803) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x112a23)) (.fork (leaf 0x1422644b819) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4582b) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb45612c0)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744a81d) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18a25444885) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x15a29446885)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f07e)) (.fork (leaf 0x16e29c51827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbfd7823a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3045f83f)) (.fork (leaf 0xee1a433863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a624c29813)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b428831) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ce32463847)) (.fork (leaf 0xfa1c436865) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x43)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a626c4b893) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d474879)) (.fork (leaf 0x1b22844c889) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a27446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7567236)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x12e23c44887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23846c899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x10a20c02803)) (.fork (leaf 0x15229c44829) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e2644b817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x13e23c0f80f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1a23344684d)) (.fork (leaf 0x1e21c437869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1822844c821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13222442809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x119882)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17d6f32a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622bc5388f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x5a034)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1a625c4a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbbd70238)) (.fork (leaf 0x1ee2dc53897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 3 3 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0xd219424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1b22844c895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1c2364688a1)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1e2384688c9)) (.fork (leaf 0xfa1e43a855) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb65652c8)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x188709610)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227c4d88f) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422744c895)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d434859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x13a2644a885) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 1 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422644b895) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13225c0c817)) (.fork (leaf 0x1762b45588b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11a804)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1a232463889)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621c41803) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf21d434865)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c23646b8c9)) (.fork (leaf 0x105177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x70060)) (.fork (leaf 0x16e2a453827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11d88a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [67, 81, 1] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1aa32462885)) (.fork (leaf 0xf61b435863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1d42a835) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1ca2a452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1b632c4584b)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x9a11406805)) (.fork (leaf 0x1d22a452829) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc458123c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1974566401f850e007e00f8cbc850f32bc143c2971961007e00f828782760a1e011828799560a1e6568287992a0a1e64b8287850e0b9e61d82e798b60b9e16b82e7991a0b6663d82d9964e31f216bcc6318e50a1e64b8287992a0a1e6188287963a30ca011c13b0047008c620413b82760a1e1748c2a827704ec143c2df183504ee097813b850e302a00fc0f3003d04be079812f825e2fe2079c0f302770bc45f240f381e604ee014813b85aa04ee5e7813b97a204ee5e3813b979204ee5dc813b974a04ee5cf813b95fa2e8200fc01f027704bc09dc2870277008c09dc2e902770b7c09dcc930277318c09dcc730277324409dcc7d027731ec09dcbf90277302c09dcc1b027730ac09dcc410277316c09dcc3b027730f409dcc31027730cc09dcc290277306409dcc0902772fdc09dcbef02772fc409dc13b05af1984566402380460b5e1748c2c8047008c16bc2df1839008e143802380463032143c12f050f0bbc5fe412f825e0a1e1788be6825f03cc097c2e717a903ce01480f385b22eea014cbb300530a1c5da401f803e00a663b8c62803f00a400fc2ef003f008c00fc2e9003f0b7c00fc2f1003f0b6400fcc5d003f317c00fcc47003f312400fc12f003f2f9c00fcbfd003f303400fcc1d003f30b400fcc3f003f310400fcc31003f30ac00fcc1b003f302c00fcbf9003f2f9400fc01f01e72eec079cbcf01e72f1c079c0f31595007e5d9801f803e2ed2097c2e7025f0b64097cbd3025f2f54097cbc9025f2eec097c12f176900a616b802985d200a616f8029804600a6177802985e200a6173802985b200a616a8029988600a66228029986200a66168029983a00a6606802997f600a65fe802997de00a65f3802997a600a65ea8029978e00a65de802980520bd65cf8ba485df0bc4177c2ef17d10bc65ee82f185262f7a16bc2e905af0b5c61742e998420ba60018c2285af0b7c16bc2d7183d0b7e60882df852a304a16bc02305af0b5c607402385ea008e177802397fe008e600802397de008e5f4802397ba008e0118bde85af0b5c16fc2f518050b5e16f82d785ae2fb216fc2e905bf0b7c5ed42e985e20ba61748bc485e30bec178c2f117610bee7e782fb9f9a2e7217ac2d705eb0bbc5f542d785be0b5e16b8bd885bf0ba416fc2df17850ba617882e985d22eba178cfcd05e33f2c5cd42ef85ae0bbe1738bd685af0b7c16bc2d717810b7e17482df85be2eb2174cfcb05d33f245cc42e785ae0b9e16c8bbe85af0b7c16bc2d717550b7e7e482df9f8e2e5a16cc2d705b30b545d442d79f8e0b5e7e28b9485ab3f1416acfc317250b0e1618f7e859f0b0c7be42cd9ef60b0e5708f788017002c71842c1801638ba15dc00b1c590ae60058e2a855b002c71442a39c4e002e56b8e2480130024005cb5d00150a8600482a196b6002a003c009000f2d640054005800a001e5a98006853f001414fcb51000d0a76002829d969e001a14dc00905372cbc0054003800a000e58b800680030004001cb1300050a6600082999622000a14bc001052f2c3c001429580020a56586800285270004149cb0900050a1e00082879606000a141cae305072b64579427d95c209f656b8af084e72b64139cae315dd09c656b827195c22bb2137c9a3001509b64d0800a84d7267400542699336002a12dc9990015095e4ca800a84a7264c005424f92d2002a126c9670015091e4b1800a84572584005422992be002a113c95d001508964ad800a8447255c005422192a6002a10fc94d0015086e4a5800a842b251400542139286002a108c00b04232504004420f8016083e49f8008841b002c106c93d001107a600581e9927600220f3c00b03cf24e400441e58016079649b800883c7242c00341e191b6001a0efc8d9000d0776464800683b7001c0edc8c50009073e00381cf918600120e5c0070397230400241c9800e072645f8004836f001c0dbc8bd000906d6450800283671d5400141b18ea6000a0d7c751000506ae352800a83531a8c005417d8d42002a0bdc69d001505e634d800a82ef1a6400541758d2a002a0b9c66f000505c62f0800682df177400341678bb6001a0aec5d9000d05662eb800682af175400341558ba6001a0a9c5d1000d05462e780068287169c00141418b4a000a09fc5a3000504f62c08002827315fc001412f8aee000a096c44900110466222800882271074004410f88320022082c417001103fe208800881f7103c00440ef881a0022076c409001103ae2038008819b0024066c4030015032e1e9800481670f4400240ab879e0012054c3cd0009029e1e58004814b0f2400240a3878e0012050c3c50009027e1e18004813b0f04002409b8752001204cc3a3000902561d0800481270e7c0024091873a0012047c399000902361c8800480f70e3c0024079871a001203bc389000901d60028075870e001a039c00500e70e0c0034071800a01c61be800680df0d84000406d83ce0002035c1e10001019e0be800880c305ec004405f82ee002202ec173001101560b88008809f0554000404b82a20002024c0a90009011e0538004808b0294002404381460012020c0a1000900fe04f8004807b026c002403b8126000201cc08f000100b60468000804f01e4000402380e20002010c06b0001007e02380008033010c0004015807e0002007c0390001) (ReplayFast.packedGroup 6 0x144e5738513855e144e26683988a1723a4285c8df04e505160a28acc8a0302f4280c0ad04e111ee107847b83ca11ee23d850189ae2b9a27acad109eb1dbc27ac81b0fb913ce0838aca89e302fc278cacb09db016c08344e9855e13a615284e9856213a657384e995a613a65288aa289bb2b9c26eca5109bb201c26ecaaf1545136e56684db898a136e57584db8cda136e0a1874289b3272c26cc9c50505097e12f8ad089af276c26bc9e10505131e15482e2878f1b441e344c58b5a13162d98aea898716fc260c9bf0e8112d645784b591661282259c68909671a1417044ab817e12ae06087b0893f07d424fc76105b5125e56484978b72125e41c856a89270aa4170448f86de12821e6c1ef0799122e568848b95a6122e3b7848b8792121e39087fa88eb1dbc569418d936e06363b487408307060c0c6c18d08390f2656883c987921f72236c5fd08db1aec3d843bd877a2b6a232c4a508cb102c232c1f50e09097612e8ad088c71b5c231c75d0e191186564846195fe00ce0198ac8888b111476f445f888a3b72221c4431e7911362218f3e889711147704449888a3b8a223c4431e81111676c8445853e3b6a221cf3908870a8479d444195a21106157825c887f105c21fc273087f1dcc3d843ed8e420fb2212cad1084b0abc212443d855e10f6568843d855e10f6154843d856e10f6569843d8ede1f6a202c4051ded10e62028ef4886f101477c442f880a3bea216cf61085b11ec7b1442b900210ae403842b901210ae568842b95ce1096266825c846308c456744218d12044220fc00708291076237841d88ce09f220dc807106510663fc8ad2882f17ac20bc60304e509961328ad088270a74209c4af072d10463a084118e96104612d83ec881f2b3c207c4b104611036573840d8a9a10361fe840d88de09f2099c64b026704cc569440b8952102e59984a4876b1d041dac74b076b096c1dac9bd05050eb61da83ad875a09c2204c8011065069e36f81a7834e2b42203cacf080f07dc11d44059de210160028ef2880712ec200ca05159d0ffe15782e487fb15341fec1190aa10fe64df8a7687ef246413943f395422b9a1f6c71905050fa656783e98ede1eba042c76f0f5d01fe042807f80fe2ba21f2c11304f9016e02d83e58b262b221f1c9c107c7117c56e43d3969a0f4e22c83d385ea128a1e8c9cb07a327841e8c433079f129c1e7cb4d09450f360fa83cd8d661c321e5c90f04e50f261ca83c78dba0a0a1e2c0bb15990f0e15283c3857e0c6a1e0c71b07831c9414143b391662b7a1d7c0bb04610eae2df8adc8753030408343a78d6e0e9e3548282874b1a141d2cacb074b2b341d2c089074b02e40a243a38a160e8e5308ae687432b4c1d0ca59074319543fc439f8aa62b9a1cec2a104f90e6e11b8ace87331544573439595a20e5636883958ee21f721c9cad5072707bc17143919f823f42173c2e71d650e3e1738eb0871b0b9c757438b85ce3ab21c4c2e71d550a6614c8d68870f0a646b34385853235921c1c2991ac50e0614c8d6086ff0a646af401f803e33e2078c0f119c10df60788cde86e303c466e436d81e2336a1b4c0f119b10a1e1438cba86cf0a1c65c4365850e32da1b1c28719690d861438cb28047008c654435f8046329a09bc13719150d7609b8c88825f04bc6294359825e3142062c0c5186d0d3e0628c3485d30ba4613434d85d2309216fc2df182d0cf616f8c1481e703cc6034135826a2fd2194c13517e50bc61788be2864f0bc45f0402980522ee2192c029176d0b5616a8ba686470b545d243219f862e4218fcae109b908ee11d8ace863b0594565431b90662b5218cc7c104c500de01b8ac8862f1dbc18bc313062b133456843138ede0c4e3bd831184c62b42187cacf06171acc3d44309915e2b7a183cad505c10c16565830581ca0c1605d830587620432181cad306071924181ca590fe90c0636a83018dca0a0a17fc2eb063d0bee5288a7a85eb11b417ac47504f90bbe56782ef817608da173cea705cf000475442999ab60a6614c8d5c85af35ec16bc2031af9008e09b8023991e008e01182d68277039c09dc0e902772b4409dc2710277187409dc29d04e504de0978137827604da011c13b0047008c62d412f818a04be0978c38827704bc09dc13b1879031661880c5986602fe05f80c5959a031630080c5959603160628ac8817f02fc565413798ae04de6378c62825f04bc09bc2e9185104be097813785be3062097c0f3025f04bc60440f3826a03ce0798bf6826b2fbc09acbf10117022c09ac5c11599022e04581358b7a2b2200fc0f1003f007c67140f199aa03c614d8cd6803f007c078c02301e304ec078ccd101e332fc078cc6301e304d4078cc7301e33164078cc5b01e3311c078cc3b01e330c4078c0f1159504d61438135803e04d60798135825e04d616f8135827604d6174813599a204d6631813599a604d665d8135852e04d66538135991a04d609b813597ee04d66048135826a0b9e60c82e7985230f214bccbf052f325414bcb2b192d04d60798135825e04d616f813585d204d665f8135991a04d6647813598f604d663e813598de04d662b8135826e04d65fb8135981204d660c8135985204d661c8135986204d66198135826a0a5e32d8acc826f31f409bcc7b026f32fc09bcbef026f2fc409bc137052f)) (q (ReplayFast.packedGroup 6 0x120e24185c2805300a45e645d38ba635ba353c5d31ae11a962e98d728d4737146e446a19b8a372a34fcdc51b8d1a766f68df08d3737b46f946999bda37ba155c2ab1c011a5e1558e028d2b0aac6ff45d18ba23b4a347c5d11da11a3677e8f008d173bf477f45cf8b9e3cca344c5cf1e6917362e68f468d0317347a445cb8b963d4233fc5cb1ea517162e28f848cfb17147c3459b8b363e3a33cc59b1f21171e2e38fa48ceb171c7d346738ba635d2338c5d31aed19be6e28dcc8cb337146e746579b8a3742329cded1be919466f68df68c9f37b46fc464785563812321c2ab1c0d19062e88ed48c7f174476b463d9dfa3c0a31dcefd1e0918e62e78f368c6f17347a546358b963d52319c5d31af118c61558e088c5f171c7d44023804633d2316c5c51f1118ae2cd8f928c53008c67b401f803e3442313c7290c4f1c74141455b8302156e0c4827c899f2b2c267c09b099f02440864483899e2b92240c4810907120c13e45598ab615662ac8aea851b047414646258c42189621a860e8c471aec56444fd89fa2b92310c8f515bd187e565861f8b22187e2cf861f9592186605c84f28c231c1c308c1750e09183e27b8ae48c1b1db4382460b959e182e3d7860b82ae1ea22b6cacd0adb022c2b6c5bb0ad9182612382828c0f031c1384601854a0b8a119c185046517ee0bc82828bf30f1c38745f794021ea22fac649083117ce3b887b08be309ac141453395ce14ce2848ad286170c2c5674415882a14ce2998aa48bdf055c20c416782b2059e0b384188bcf1ad42f3c5b70e8117960b185e18176041a2efc40f0bbf01741cd45dd8ede1ec22edc5310bb72b9c2edc4150bb710ec55045d9808209c22ebc6430baf192413945d58ede1eca2b7c56f159110ee158843b904a2b421afcae506bf10ec27b43338d720cce359823086572ab453d432386560c8e1998ae885e30284178c0cb02950b5604e82d58152052a0b4c16905ab1a2456642978e321d22143c685050f1a2416d4135825609c207bc3c70fb903c66318c6a803f007c011c0f100472b2c011c287004704bc011c0c500470ba4011c2df004703cc011c13500470bc4011c02900472f34011cbc70047008c07bcccd01ef32fc07bc35901ef03dc6234287850e0a5e09b829798c631aa143c023050f333c143c367050f3334143c297194500a6014828785aa0a1e1908287971e0a1e5c6828786460a1e5cf828795ee2e82011c2870047008c1afc35d06bf31f41afcc7b06bf0d7c2eacc950bab2c9c64b45d39ada174e3b38d6a8557174c155cad305571754155cad5055737f4155c2ab1bf5174e2e985d795ce175e6fe85d7904237ea2eacdfd0bab0b146fd45d39bfa174e15b8dfa8ba33b342e8c29d1d9d173e79785cf800e3cc22e6cf450b9b10d47a145cb9e9a172e0048f4e8b8f3e842e3cfa30b8f171c2e4ca5b15a5171e7d185c78a2e3e822e2cf810b8b2b942e2c4031f05166e7c5859b9f1a166e2cd85c3882a2b9a2cdc59b15c917060fb8236846707fc1194141883a0e7a09cc141027304e457545bd8b2216f635d8704834b057413940218042069600a8ae8833f06940cfc19f15d116e671985b9907638d2009ce450027391c009c85900272134575400d806a0036009800d801a2ba22d8c58715d516a606d85a981be2ba224fc49f0b5116be35987048b531d8456a45a78fb62b422d2cad30b4b19442d2c7790831168e3b0851a8b430014139459d89fe1676266858484171dd4105c20b15a1166e7c5859b899e3e322ccc7b1159d16567db8fb88b27133427f428f851e2b4a0cdc04704e1065e0cd8197832e2ba22c7c0d1072d163667d858d8dbe33f22c5c6db15d510d621a8ae48b132b742c4c8950b132df4449456b8ad62b222c2cae70b0b10542c0458385e204d22c0caa315cd15fe719857f908a38d22bec1f70475033e56680cf828a033e0a380cf819e04722bdcaa515cd15e65738579953e15e65bc8aa48aef2a7c573456d828a15060648ac8858b0b142a045698d6a15a62c887048acf12ec2b3c4b114f9159656e856586aa159657f835a8ac3201c2b0c80f0ac32b4c2b0c1f715a10eae22d83ab88ba0eae1d587408abf1f74568423984722b3a2aec8330abb05a4172452f959614be297855d81ca0422093cacf024f02c41cd411d823a049e09382708aa72b4c2a9c28b0aa7011c14741a18342154e0cc827c8a5f2b2c297c5210a5f13cc297cb150a5d13e626684f88aa307dc2a8c20b0f61152e567854b83ee08e2162c2bf058b202456942b7856e0b16162854b95aa15064088ad0815f2b2c057c0d7015f02bc08842639582098e4da8a76826304c4131c13304e1081e40b8207901e081e56882078332081e1038264833b2b440cec261033b098c0cec0df033b067457444d5959213562b984d596c615b220ac4d5082b288c56841c1837207060e084148a7b2b4429ec20b04c506b60d6827c8a6f0edc13844af95ca12be07284af81ae12be13884af895e14de1db84fc88eb11d45684535815e14be06182708a2f294c28bc51715cd14ae1a98adc89ab1354572414d829a2b3201ec03d04e1149e568852784c2149e3bd852784162b4a290cacb0a430424290caf9021909861308ad08a3f13f428fcb5f09f1147627c8ae48a371acc3a04519851a2b4a0c6c08b031b02240c6c18d15b9) (ReplayFast.packedGroup 6 0x19be747866e8d333a3433746979cba39d234ace5b1ce918fe72e8e768017002c72143838c7e0e0a327c63f0c9d18f631e864e8d1f363c6d3468d9b1a369a345cd8f1b5117466c68da88533350414c444d9a82174200fc01f1a510d9e00f8d2686bb0d741b34137826e1132224c44918cd03160628c668d133ed47dc4321973e0c8233ecba1064111165d08444887310e47ae4437886e3d6a202c4050cf91a062028f16870f10147884385870e0e1233fc3871e1919f61c38f12870b0e147874679870a3c2a062c0c5189903c606280f088930314224462f9f3a18ba33acf9b0ce9171e7cc85c685873dd416142cf9ee20b3a166cf6f0599110e79384428ce73c94221442f9d8610ba338cec1085d0b9e75282e68cdf3a8c173438f9d420e3a32cce9f071d0e3674e838c8caf3a6c1c6438b9d320e2a329ce9707150e2674a83888ca3194472640f381e638ea328c0f31c6d002e710800a8583387416042bb9c320aea15cce1505710ab632882ac8547384415640f381e60a8a328c0f31c250e0e6f583828c9f37a41c143819bce0e02323cde507010dfe6f1837e8c8737841bf43699bbe0da2320cddd06d10aae32082aa86c3376415540f381e60d82320c0f31bb518fe6e186568c7b370432b463b9b7e196231ccdbd0cb118de6dd866e8c6b36e433746339b6e1a82318cdb50d4118b631686a2869f36c435140f381e60d3a316cdb301e703cc6ca462b9b3203ce0798d7e8ba703cc6c142999aae0a622e8cd5905310d366aa834c8b9f354c1a6433d9aa20cf22e6cd4f06790ca66a683288b97352c19443278b960c9a192cd47064d03ce07983248b973524079c0f31a5d171669980f381e634522cdcd1901e703cc67f45839a0603ce0798ce888bf03cc676437d99920df21b8ccc706e10db622f836c85d3330c1b640f381e60ba222fc0f319890d9e6528366889b328c1b3436599420d92225cc9f06c90d8e225836285bf326c1b140f385be03ca225cc9d05bf0b7c63f412f85be320a078c12f01e10d661ac80f085bf319416fc2df1895112616f8c4e805300a42c143919f7a0e42223cfbf07210c865c68320888b2e3c19042c3858618aa167c2cf0cf10b36166859a85870b0c31642cf859e19f2166c2cd0b89110e2218634887310e433f4437886e172a221c4430c6d10e621c8680886f10dc2e64443888a111a21cc439089910de21b8442888b3cb431c44399e561a2221bcf290b9d10be217863a880b101431e4387870e1a321c2c3850d1510be224842e880b111421b4387870e10121c2c385087111262248eee888b11147764387870e3baa1c2c3851dd111262e98448888b17442254387870e11121c2c38508bd174e765863e8ba33b2432043879d8e17421c2cec50d1d0a8e70782a28707193c31843818ca2190a1bfc6530c8d0da634d869685571a7415543618d2a0d866eb8698869f36bc34f4299853218ca1a6c3870ce10cf61c2867286530e0c352432787021a9a192c5d3064b35141bf42e999820da2079cc9906c1031607980c485bf0b7c1a740f381e60ba216fc325069903ce07982de864b0cf4192cc05064b0ca4192cbcb064d0c86192832186422e8a2e4c5170b911e1e3108ada8f0b0edc3c2cad10f0b1b7c3c2c3b10f0b09c43c2c1fb0f0b13ac13046938b3e1a4e05f84f28b3b3eec2cecfbd072115762ae82e28b1f1674572443f887e2b3a14ec29d0b1d15b62df856c8a371704567423384662b3a0e0c007038111b60fa851a881311b456743a588122b52042c085159d06be34983a4827306bc09c44f789ee2b9216ac2d515990bc61788acc882b294c20a4237846e2b3a28fc51f15c911862498ad487fb118401b429387fa2b9a03ec29300f9113e004844e85230a44569428b85162b4a0bfc29b02fd15362a68ae68f071ff4569477d8fea2b4a3bac7f715a50d5e1ab8adc8eb713dc5724759953a2b9a3abca9b15cd00c60188ac88eab1fec56947538faa2b423a8c7df15a11d3e3ee8ad08e8f1f6456847378f5e2b3a399c7ad159d19b63368acc8e6324d456f431f89060c7a2f1c0030bc504ee06c813a8e5f0a844b5472d853e23722a7c54f15cd0a261448ad28aab1554573472b90de2b6a14ac00712a904360868aca846b08d45674097852a025a16ec2dd15a90b8e1718ad489f713ec57244ff89fe2b92394c2db15a90b861708ad48ae715cc56445718ae22b220a3c147159904260848aca8217042c565411182222b2a392c7ab159d1c6e3d48ace82930524566414b82962b321aac35515b90e5e14e839686b70d6c56e4035806a2b22017c02f15911c5e4348ada8e27219c56d46ad84d61ab2381c1fd0e071e0c568470195a61c060bc870182f61fea37fc28715bd03ae075827c8dfb2b7c37eca7b0dfb2a2449a46fb8162043237bc89115b91bce56586f38182041e02c8106874722bc4f643538a2e0d4e1d18ad286a32b741a8c35306a30d44379c37306451ba64c086e992ea0a0a373cacb0dcf016c373c5910dcf02bc56446df81ae1b7e07282708db30a7446746d395b61b4e1dc82ff86de0bfe02c82fe8d9f0a94367c2af0d9f2b4c367ca5115cd029604e80a5814a1592362cae50d8b2b9c362c4cd0d8b0e7c362c48d09fd1b0615286c1855e1b0656986c185f62b9a357cae50d5f133427e46ad848e17ea2e1c3c70e19))) (q (q (ReplayFast.packedGroup 6 0xadc165c3c705971c2c165c43505971474165c53f059712a4165c36f05970dac165cadb05972ba4165c82305971ba4165c97505971c64165c77f05971044165c7830597198c165c1250299064e25b81938972064e565819382c6064e05d8193821a064e2798193801e064e02d8193809e064e367819395a2064e1e381938876064e528819395a6064e154819383260b2e02182cb84060b2e13b82cb83fe0b2e16588758e1621d621a88758a3a21d6267887590b621d60a78875904621d61b5887588d212a2165cad105970e9c165c6b50597287c165cac905971d4c165c089059703a40cac85b029d064e56981939596064e279819380b6064e5688193878e064e11d81938d72064e3858193886a064e28e8193899e064e08e81938512064e43981938326065636981958dd2065638e81958cd21d2a0c9c05503271ae40c9cac90327064c0cac5b7032b0654165c74b05970b2c43ac62710eb0a8418f4873829a21ce585814890e32b2c438cad510e3058c394486f8c2a09ca436c0a3033521ae138886984020e6a42fc85f1595219e1dc8ada90cb091c432c24d0b01217e2c8885f80b6217e56d885d877213ca42dc3d710b70f74138485994ae216652687cc8fa71b3c3e9c2b10fa51826380860890a31b7c08843399cf60ce619c8e78909b1b7c0864849988e212630a8c48811b023408e48478dbe1102413cd9b104d19163268644908b2b74422c8ab0fb520e60fd812690670c04419c009034d20be6cd882f9c7a209e31888278c820ae23ecc7d9178d1ff63618ac88c8b04c4322c6450ffb0a7c139418b83161ff60c387fd8ffa1d02205c9bf0817270c205cadd08170dd420546d98c3a09ca04bc83f0db1018e1b9806380c6025a411c0831047021c57448219e0e20864908f08903f1ad440fc58b066520760458740902f1c3440bc6ad0e9120461d3870c901303a4138480388a609f23fec5b715911fee1f687fb8efe1d523fccac90ff3022456e47f7835a0fca3facad50feb058c18347ef93561fbe4dd82828ecf2b443b3c6f30ecf2b243b3c6b50ecf16dc3b3c7290ecf1d9c3f7c5e70fdf1d2c3f7c9ab0fdf0a0c3f7c3c70fdf05f43a747ed88762b9a2d0c61d0b43168413847e3949a0fca3f0c3c70f8d0cd673d8335866a39e23efc8430e251f762f487dd8bfe09ca1d4cacb07531f1c1d4c70707532b241d4c05b07510c3672a830d9cda0c36745830d8cb20c3675f830d8d360c36339830d9e420c361c3830d9d7a0c3632b830d9d0a0c36743830d9cf60c3673c830d9cd20c3619a830d9c9e0c36138830d9c8e0c361868e448fb720e437b47d980b62f22091c1230dbd1f5e5288a7c8fab07f43eac1f70ef91f4e0fe87d383ee10623e8c0df0fa3036c3e8c3230dbd12067b1848189023d823e7c6cf14f91f36573862385522b4a238c0b908e3188c38d446988e211a6234827c8f972b2c3e5c10d0f972c1408847c98c9a1f2632282728f8f1c343e3cb610e0d1f162e58d848f872b9c3e1c91b0f87275c2bd47b99c661ee61768e348ee32b3c3b8c7710f731aac39b458b81822b2229ec6d70b150c4e189853d8a7a2b4a3d8c2bf0a791ebe56687af823a05223d6c8070f5b15843d6cad30f5b0afc188454d95ce153615b854c8f5734b43d5c6271a551ea66bd87a9841635f23c9cf630f270bd47b043cb9cf60f2e73c83cb8f260f2e4398aea834733f40d1c1a319f506b648a83ca834f069c0d647978536135a3cac10f04f91a8e3a486a3852e1a8a094cc7d025304a463d47939cf61e4e43e8e788f2326b43c8c7210e891e3e2b687408f1b108c3c6c42904f91e2e7b1878b89ae3d82260c5bb09811e2614187898eee1e2638c87548d4f26fc541456f908615ba352c09b04c9067e26c8576832f065c0cfc19f04f91a8e39082828d433964350ce550d431a64350ce710d4339b4350ce890d433a14350c6590d43195c350cebf0d433af4350c69b0d430e1c350cf210ce51a7e269851c8a672004299c80f0a6519465738651900e2b4a089c05f022709f4089c4270227044c253463389a613f2316cae50c5b2b2c316c4cf09f70ec427d43bb87762b921bbc37715b50e261c48eb88c03399474145d39cca39f22e2ce391c950aae71c8e5085470aac151436186c20a8a22fc45f0c65166e6cb8632869f117c1a745839b2e0d3a193c3271b010c961928d8086db0db469844e39a2e34c2270c36d1a6d137e68b8d3686c733ac68042e999d6341a16fc36305d10ab616f82e881e7174c079c0f3055b0ab4155c2ab09bf171422fc59b08bf160c193c32708bf138c1b6c4e106db137c1b6c45f06db0db41b1c12f06c503163008ad4805300a4062435980520d62078c02901e118ae01486a08ba700a432840f3805203ca156c02905590aae01482aa8b8b00a4316459b805218aa2c1c0290ba50c9e014832689c700a42e244e18052166a26fc0290b05117e014845e86db00a41b6436380520d8a224c029089104be014812e890b00a434f42cb8596138a1bdc48506f504de27084de81e303c409b46a181e2321234fc0f10d410d661ac869e8893112464040c5818a3202350c449190d1a7e0628c86825f0314097462f8c5e3eca34ec62f1f610b0e7b582c28d033da4161444388863d7a339c6731ebd10be21786808ce319c4340469b885e3c52173ce8f05cd) (ReplayFast.packedGroup 6 0x21fe42d887f823a051a43cc11d0b490156565805595aa01560b1805595ca015605d805580aa21e643c887f8d6621fe43e887f94ee21fe53d887f940221fe17084ed959613b636784ed90b213b656884ed90e213b61e384ed95b613b638784ed877213b243ecad510fb07d4394487b878e2b4243cc05510f32b2c43cc0bb10f32b5443cc16310f32b9443cc9bf10f32b7443cc6b310f326ac43cc9bb10f30b8443cc72910f307d443cc7d310f30ec443cc3b910f32b6c43cc87110f32b4443cc6cf10f30a9443cc2b110f31c7443ccad310f31e7c43cc87710f3106443cc75510f3049443cc71910f3216c43cc6e910f31b9c38248718b8621c61e3881b96d61c3a3e9c9bb0fa726ac3e9c6b30fa72b2c3e9c10d0fa713cc3e9c05b0fa71f4c40dc4351037147440dc251103717e456847d38d661c1238ec6cf14f9199e380828280ab2b2c02acad500ab058c02ac05505c10b2e21a870484f7185409d405595aa0156572805590e2015602a827b959609ee0b1827b817609ee25d827b846209ee1cd827b83ea09ee165827b877209ee56d827b876e09ee1d8827b8d7209ee38e827b84f6199e40e866794f6199e42c86678cce1f4e56987d3823a1f4e10081948ccf1ae4333cacb0ccf02ec333c7410ccf0a5c333c6e90ccf1c14333c05b0ccf0444333c0430ccf216c333c6690289198e08e887284f72b2c13dc0bb04f712ec13dc23104f71ae413dc39b04f7058c13dca6904f7086c13dc9ab04f709ec331cad30cc70474331c2010cc721cc331c85b0cc7053c331c08b0cc70224331c74b0cc72b24331c85f0cc71c14331c6e90cc706a4331c66709a909ee565827b817609ee118827b8d7209ee1cd827b82c609ee13d86638e06198e43b86638fa6198e56886639036198e1e386638832198e3318879824a21e602d887990b621e602181108fa702ec3e9c39b0fa7058c3e9c8390fa71f4c43cc85b024921de565887782c621de0458877811221de2088877959221de4ba887790be1c12436c1fd0ea91c760fa871d95ba1c764df865f903a197e3a0865f8986197e0a6865f90da15b2165c23105971ae4165cacb0597058c165c4f30597183c165c05b059710d438242898112053a02ac05514ed064e1ce862680ab2b5402ac87100ab2b9402ac9bf00ab2b7402ac9b500a904960a28125964e053a02aca7d00ab26ac02ac9bb00ab1b3c02acad100ab0f1c02ac1f300ab0f8c02ac06b00ab07d402acacb00ab02ec02ac16300ab049402ac3b100ab0ee402ac3b700ab2b6c02ac055032708c40c9c39b0327207c0c9c05d0327064c144cae705130adc144c2a905132b4c144c7030513198c144c05b05131644144c11105132b24144c0430513063c144c0890513216c144c27105131074144c1450513053c144cb27051302a4144c0b305131e0c144c55505131c8c144c4c90513113c13e41939596064e05d819394a2064e5698193823a064e100819390e6064e42d8193829e064e04581938112064e3a581939592064e42f819280ab2b2c02ac3b900ab2b6c02ac3b700ab0efc02ac3b100ab26ac02ac9bb00ab1b3c02acad100ab0f1c02ac3e300ab02ec02ac16300ab12dc02ac4ef00ab139c02ac05505132b9c144c2b705130aa4144cad305130a24165c23b05971c0c165c2cb0cbf198c32fc7390cbf1ad432fc7830cbf2b2432fc0890cbf1c7432fc65f10e51c76593871c8cc72b4c331c70b0cc71ba4331c9750cc71c64331c4110cc71e0c331c08b0cc7198c43ac14d0e3b051438ec04710b50b2e57382cb95960b2e02d82cb8b220b2e08882cb87fa0b2e56482cb80860b2e03382cb81120b2e42d82cb84e20b2e20e82cb829e0b2e054855485132b4c144c3c705132b2c144c0bb05131ae4144c28905971c2c165c6e9059725d4165c71905971dfc165c41105971e0c165c08b0597198c165c14d05970514165c11f10b50a26573828995960a2605d828980b60a262c8828982220a265648289830a0a260448289883a0a2625482898aaa0a261ba82898e620a261f5828984e20a2601f828980820a260a78289868600d202acacb00ab02ec02ac16300ab294402acad300ab0a9c02ac11d00ab21cc02ac05505130804144c85b0513053c144c08b05130224144cac905131ad4144c85f05131d2c0c9c70b03271ba40c9c1a90327199c26a405590e6015656980558476015614480558d72015602a819383260b2e38582cb8dd20b2e38e82cb8cd21d2a0c9c87303272b2c0c9c05b032716440c9c11103272b240c9c0890327053c0c9c85b032701040c9c0d5032700d40c9c343032712a40c9c46903272ba40c9c1d7032719a43a54125935604964dd81258d9e04965688125878e04960fa81259596049605d812582c60496279812580b6049609281938c1e064e40f8193886a1c2a092cacb024b058c092c0bb024b0434092c4f3024b003c092c05b024b013c092c6cf024b2b44092c9bb024b26ac092c1f3024b0f8c092c06b024b07d4092c4b9024b064c092cae7024b0adc092c2a9024b2b4c092c2cb024b1ae4092c739024b1ad4092c23b024b2b24092c043024b1c0c092c089024b1e0c092c12510eb053c43ac85b10eb132c43ac09910eb147443ac48d0aa90496573812582560496092887584e221d65748875899621d604c887588ee1552165cad30597)) (q (ReplayFast.packedGroup 6 0x6a6356888c82b316440accad502b310ec0accacd02b31c140acc43502b31ba40acc54902b305e40acc17d02b306a40acc75b02b314740accad102b3159c0acc48302b3293c0acc75302b317a40acc57502b315cc0acc66d02b320fc0acc52102b3056436c45e9817e17a62f486d38bfe1b4e36c810c80a72b94029cad500a72b2c029c87d00a70154029cacd00a72b6c029c3b900a7014c369cae70da72264369c2e10da72b44369c2a90da72b4c369c6fb0da7179c369ca770da729ec369cac90da7100c369ca570da51bee17086fb95b61bee1dc86fb937e1bee4da86fb93861bee56e86fb88621bee1b786fb89521bee29f851c8da71bcc369cacf0da72804369c6b30da722442e145498d9e15262b3860e80a72b2c029cae500a72b6c029c3b900a721f4029c05500a72b34029c0530a93179c2a4cac90a931bcc2a4cacf0a931acc2a4c4c30a932b74112cadb044b10c4369405395be014e41080539e32014e565805395ca014e56d80538772014e77280539cc2014e56a805390fa014e02a8053959a014e6a180539a26014e64a80538fb2014e0788053997e014e1be80538c52014e1b38053888e014e70680539f56014e4df8053936a014e4d580539386014e4dd805395ba014e74980539eda014e17080538e52014e44080539eae014e3dc80538862014e1b7805380d6014e21d805383e6014e68680538da6014e75a80538952014e69180539592014e2a480538532014e35a80538d12014e673805399e2014e68480539a3e014e69f80538b9e014e43c80538fc2014e456805395a2014e6d580538c9a014e225805386e2014e67780539a0a014e68d80539a76014e2e680539b16014e7cb80538a3a014e3ad80538d3a014e24180538806014e25c8053896e014e3eb805395a6014e6ea8053854e014e16b80539b0e014e17a80539ec6014e34080538ece014e1418053844a014e723805380a61bee34586fb8c7a1bee6d286fb80161bee31c86fb8d2a1bee32386fb8d321bee16086fb9c821bee72b86fb9ce21bee74486fb8cb21bee75f86fb8d361bee33986fb9e421bee1c386fb9d7a1bee32b86fb9d0a1bee73686fb9ca61bee71f86fb85761bee32186fb8c6a1bee6cf86fb9b261bee11787d280a72b2c029c2b100a7014c37dc0d50df51d9e107876685eb1e5c17a48ad8d9e22b62b3875a90f32b3c43cc5fd10f31d6c43cc40306151f862a487e188761f8656587e195b61f861dc87e190f21f863f08ad090f30a9443cc6cf10f3159c43c48a9940221c2452c4f50c45228e33b8ade9143391c450cb451c89227e719889f85fa38d244ecacb113b02c444ec23b113b010c086489b9596226e02d889b8b22226e2c584f291332b5444bc2af05c1225615282e0910b35ec442c7031af91936315864d98fa193663d864d8c9a2212325cc7d0c97192c63d43378c820cde69a8337866e18c23e2cd851b350cde3e28d9a865b0cdc196c32d15d1224e21a860e912310d43ad488f8662113a43cc87909f92236367888d95ce223621d888d8b0a13f2380c6bb0bf1182678386099e120fbe1f7860987d609c2165c23105971d6c165c6b9059513a630484e98e0213a6274888d849a0a0a120c6cf04830904446c5670735222e41086a09113311c444c0e71891184e3098752910b318c442c359110b221462340539596014e19a80538562014e138805380a622260708108910f39ec443cb4b1cf122166318885959622161ac88858c562216624888598f62216099827a90ef2b9c43bc28310ef136443bca1f0b0121760d6822880ab217402a486595aa21960f7872890bb2b5442ecacb10bb058c42ec1ef0e5121165678845830e08c2420cadd108316ec422471d938a1612276ce3309db210c71a433b92f20cee4208294865f2b7c197c1ad065f142c39842b19cf60ac673c82b186760ac61978ae8832b2b2c0cac06510b90156572805580aa065656a8195959606560b1819590fa06560ca82b185c20ac656782b18d660ac63a082b181160ac656582b182c60ac615884ed817e13b605e84ed817213b605684ed959213b62f384ed898213b656e84ed861613b650184ed89da1c76568871d8b321c763b7871d8ee61c76569871d85521c7643f871d95ce1c7614f871d84e61c765278a7a89db1b3c53d42b195960ac60b182b194ee0ac653d82b1940213b20cacad5032b2b2c0cac163032b21f40cacacf032b1acc0cac9bf032b26ac0cac9bb032b2b740cac2e1032b22140cac3b1032b0ee40cac3b7032b2b7c0cacadb032b21c40cacad1032b1b3c0cac2a5032b0ac40cac2af032b1e240cac975032b08a40cac1950e3b02e438ecac90e3b164438ec8650e150656152819595a6065636781958d660656565819582c6065638e819590ee06565018194845308a42bb47898f122b4a442c9bb110b26ac442cacf110b1acc442cacb110b058c442c885110f02fc443c30b110f2814443ca69110f1d6c443c4fd110f10d4443c5c3110f2b44443c2a5110f0ac4443c2af10f108a611483f2910b1acc442cacb110b058c442c10d110b13cc442c05b110b17e4442cad1110b0944442c4fd110b100c38e488389a60982440ccfd11030c0467d4879959621e612888798b0a21e608488798c1221e602d870a832b0abc0cac2b1032b2b9c0cac1ad032b000c0cac8790329) (q (ReplayFast.packedGroup 6 0x134119c71304672ba4119c2fd04670204018407d959a01f6569807d878e01f615b807d8e1a01f6374807d92ea01f638c807d8efe01f6208807d8cba1e0a012cad5004b21f4012c053004b0b84012c007004b2b9c012c899004b0154012cad1004b2b34012c9ab004b26ec012c3c7004b226c012c02500fb0e9c03ec975075100965688025855200965698025856e009638280258dd200964ba80258e3200963bf80258822009632e8782800f014c003cae5000f2b54003cacb000f21f4003c055000f2b34003cd43000f344c003cc95000f1f64003c0f1000f32fc003c37d000f18a4003c367000f0094003c3b1000f0ee4003c3bf000f0edc003ce5f000f0d5c003ca77000f29ec003c6c1000f2934003cad1000f1634003c64d000f3434003c44b000f348c003c371000f0a64003ccf3000f3424003cd1f000f34fc003c5cf000f0904003cad5000f1b04003cad1000f1634003c2fb000f2b4c003c2a7000f2b2c003c87d000f1ca4003c1ed000f07cc003cdab000f29ec003ca4d000f29dc003c403000f3754003c5e7000f2b24003cd43000f344c003ce0d000f0304003c2d7000f207c003cd89000f339c003c4c3000f1a2c003ccef000f2b74003ce93000f18f4003cd05000f227c003c69b000f346c003c00b000f34ec003c5cd000f361c003cda5000f18e4003c00700fb2dac03ec9810bf1001e706800785f6001e6ea80078c8e001e16080079c82001e34b800795a6001e16b80079b0e001e56580078182001e223800795aa001e15480078d12001e43e8007809e001e53d8007949a001e53b80078806001e7ac80079dce001e7d580078876001e7b680078b16001e003807d940201f66c9807d846601f61cd807d9f2e01f66cf807d8f2601f613a807d8d3a01f631a807d8d0201f6695807d8c8601f669a807d857601f62e5807d9c7e01f66c2807d905e01f22c5cacb0b17207c2c5c87d0b170f1c386443b95be10ee457843b8dfa0e8a1abcad506af10ec1abc05306af21f41abc9ab06af26ec1abc3570b172b3c2c5c6b30b1721c42c5cad10b170a942c5c6cf0b170c8c2c5c7890b1725d438643579a860d5e689835780aa0d5e64a835795960d5e3ec835781e20d5e65f835786fa0d5e314835786ce0d5e4d5835793760d5e44083579a1a0d5e691835785320d5e572835795aa0d5e4df83579d260d5e56e8357804a0d5e566835788760d5e029835790fa0d5e1ab858b95a2162e6d5858b8c9a162e225858b86e2162e679858b9a12162e68f858b9a7e162e2e7858b8b1621c234dcacb0d370ac434dc4e90d37013408845e9835a1cc22c5c9b50b17013c2c5c9ab0b1726ec2c5c8810b17270c2c5cf570b173db42c5cadf0b1720842c5c3bf0b173b9c2c5c3b90b17397c2c5cf190b170edc2c5c3b10b17344c2c5ce0d0b171acc2c5c6b90b171ce42c5c81f0b171ad42c5cd930b1733942c5cd2d0b17100c2c5cac90b171a3c2c5ccef0b1734e42c5c7d70b173e5c2c5c89f0b1703042c5cd050b1717342c5cad30b1737542c5c23b0b17346c2c5cd8b0b1708042c5c63d0b17368c2c5c2710b17002c2c5c6390b170cd42c5c4470b1738342c5cad50b173eac2c5c4030b1712dc2c5c7d70b172b4c2c5cdd50b170aa42c5c2d70b17191c2c5c6890b17361c2c5c2c10b171a742c5cd9f0b1739042c5c6350b171a5c2c5c6430b170aec2c5ce3f0b1715242c5c6810aeb3d8c2bac2f51ec1152672c85499ce2152674485498cb2152633785499d7e152634d85498d42152633985499c7a15267908549857215261c385498c82152675e85498c62152632b85499b36152674285499b0a152673685498b96152672985499a6a152672385499c8a152642b87aa89d30cd4274c2b101ab0354138435793760d5e4d5835795960d5e15283578d9e0d5e56983578ace0d5e40f835786460d5e1ab84e9886a13a64ba84e989fe13a63c484e9882213a612184e98b6e13a62c5839a86af2b2c1abc6cf06af159c1abc81f0e190c8e3678323854a13a2012c053004b2b94012cad5004b21f4012c025064729dc191ca7b06471b04191c40306472934191cad1064704ec191c15904832b3c120ca0103531acc43841599596056644d8159903e1c1209dc4350c1d0096029802595ca009656a802590fa009602a8025935600964dd802582b2009656480258a420096012813b959e04ee359813b90e204ee568813b8f9e04ee128813b880613f2012c053004b2b94012cad5004b2b2c012c9bf004b0154012c159004b2b24012c521004b21f4012c729004b26ac012c9bb004b07b4012c1f3004b270c012c43b004b226c012c0c1004b13cc012c1a9004b2b44012c3c7004b0094387407d95be01f678c888a809f3adc027c3b31d6900965688025809a00960608025809e009656e80258d66009635c8025874e009640f8025847600961508025943e00962018025896e00962b380258fae0096527802595a600960ff80258406009613a802584ee009613e80258ea6009630a8025827600961918025889e0096248802588d2009657480258102009603e8025804a0d5a0d4c2410fa5056656a8159937605664d5815990fa056656681598b22056635a81598b6e05663a5815982b206a656781a990f206a62fe81a990e206a621a81a9861606a656881a98e1606a620181a99132) (ReplayFast.packedGroup 6 0x12e29f804b95ce012e223804b8176012e536804b9376012e4df804b8b0a012e56e804b85ea012e02581138312044e121823c80db1c0c036c76f0475011637d8ad2804f1b4c013cacb004f02ec013cae5004f0b94013c9b5004f270c013c9bb004f26fc013cadd004f10cc013c4a1004f129c013c36b004f0dcc013c06d004f07f4013c04b004f159c013c4b9004f12dc013c137004f0b1c013c2b5004f119c013c46f004f1074013c55b004f1bfc013c873004f009c022c113008b0514022c85b008b0814022c11b008b01140bfc19702fd044e04181139046044e0cb82c8804f009c089c113063f2ba4164c05103a10b1e09b82c795ce0b1e52882c795a60b1e08e82c78dfe21ca09bcae5026f2b2c09bc4cf026f0ec428e404b95ca012e219804b95be012e172804b894e012e036804b888e012e565804b89fe012e307804b8c5a012e143804b821e012e29f804b863e012e1db804b90e6012e09b804b823a012e02582c785920b1a0fec2e503fb111c0fecae503fb0ffc0fec2a503fb1b3c0fecae703fb2b4c0feca7d03fb159c0fec58f03fb07f41e8c3d10df70fb43aa46b193761ac620886b18d621fba36ccacb0db31c3436cc7050db30f1c36cc05b0db3214456846d395ca1b4e17286d38e521b4e3b086d3936a1b4e4d586d393861b4e4df86d395ba1b4e24786d38d161b4e21a86d389421a6e1b7869b95b61a6e119869b92ea0e9a345c7610d172b2c345c0bb0d171c34345c7c70d171c1c345c3a90d171acc345c6b90d172b24345c05b0d170ec4345c23b0d170444345cadf0d17010c345c85b035d123e4dd848f9356123e247887a8c53261c314c867112507f60fe86298f3e0e6a2c5c3e115b9123e223848f93560c8a223c2b70fd90bb61768ada88770f6421dc3df0dbd0efe0c283bf83f208d21bac74306eb2dd43a2435f95be0d7e453835f92361cc2153c735054f0fb4153c71f054f1c54153c70b054f1b84575400795aa001e00382a783de0a9a1abc3b906bd0b5e2db82d78d861d02153cad5054f2b2c153c16d0e51001e56a80079596001e0b6800684eb2b9c13ac4cd04eb0e7c13ac6c504eb12dc13ac15904eb1074120c185047508ce40d870c82b32b9c0acc4cd02b307e40a0407d8762042a029c39f00a7123428e40258862123a003c025000f2b54003c87d000f014c003c2e1000f001c03ecae700fb0aa403ecad300fb226403ecad100fb29dc03eca7b00fb295c03ec24100fb2b5403ecacb00fb2b9403ec87d00fb014c03ec2e100fb001c03ecae700fb0aa403ecad300fb009403ec05500fb2b3403eca7b00fb295c03eca7700fb100c03ec5e700fb2b2403ecf5900fb350c03ecd1300fb325403ec7d900fb03c403eccbf00fb0df403ec62900fb226403ecad100fb163403ecd0d00fb348c03ec64d00fb112c03ec37100fb33cc03ecd0900fb347c03ecd3f00fb173c03ec36700fb0a6403ecdd300fb36ac03ec2b500fb111c03ec59500fb1ca403ec06b00fb383403ecfab00fb221403ec0c100fb207c03ecd8900fb339c03ec4c300fb1d0403ec74900fb0a5c03ec68b00fb33bc03ecadd00fb3a4c03ec71500fb1c8c03ec6e900fb18f403ecd0500fb227c03ecd2b00fb056403ec70500fb346c03ec00b00fb34e403ec3b100fb0ee403ec3bf00fb0edc03ec05b00fb161c03ecd3500fb173403ecadf00fb3c6403ece5f00fb3b9c03ec11100fb172c03ecd8700fb361403ecda500fb07cc03ec04f00fb10b403ecda100fb18e403ec69b00fb18d403ec64700fb190c03ec2c100fb0aec03ece4100fb38fc03ec69700fb01f4119ca010467364c119c39b04673e5c119cd9b0467010c119c69d046718c4119c60904671904119c2b9046738f4119c6a104671a04119cf6d046722bc119c3a3046719dc119c731046706d4262407d8e9201f6391807d8d4601f60d4807d854201f61cd807d846201f6021807d830a01f60c7807d84e201f613e807d883a01f6198807d88a6113a012c87d004b014c012c2e1004b001c012cae7004b2264012cad1004b26ac012c9bb004b06a4012cacf004b2b54012cacb004b2b94012c87d004b014c012c2e1004b001c012cae7004b26d4012c42d004b013c012c729004b07cc012c9c3004b3d5c012cf6d004b26fc012ce93004b2b74012c9bb004b26ac012cd43004b344c012c055004b3254012c7d9004b03c4012ccbf004b0df4012c629004b2264012cad1004b1634012cd0d004b348c012cacd004b1934012c44b004b0dc4012ccf3004b3424012cd1f004b34fc012c5cf004b0d9c012c299004b0aa4012cdd3004b2b4c012cdab004b0ad4012c447004b1654012c06b004b3834012cfab004b2214012cd89004b1a2c012c63d004b009403ec3b100fb0ee403ec3bf00fb0edc03ecf1900fb397c03ecee700fb01f4119c6b304671ae4119c3a704671ce4119c81f04671ad4119cd9304673394119c975046734b4119c4ef04672b24119cda3046733bc119cd3904673e5c119c89f04670304119c63904673414119c5cd04671a74119c00b04671a6c119c23b0467191c119cd1b0467361c119c68104670b04119cd9f04673904119c63504671a5c119c64304670aec119ce3f04671524119cf0704673c24119c6090467151c119c3f10467010c119c049046712a4119c11104670dd4119c05b0467))))) (q (q (q (ReplayFast.packedGroup 6 0xc32202c6d308090e16369838485331b4c33c40f38c5a03ce03480f2803f007c14c444d803e1132014c06900510d660348358889301a4224412f80d204ba0bfc06902fd0df6034837d8c5a1382174c62d05d10b7e03482de81e303c41be462b80d218aa338c6d30ce1117e316845f80d2117a217c6d3085d110e345844286c718b41b146738d1619ca21cc68b087110de3458436870f1b4c1c3467f8da619fa1b6c06906db18b41b6434f8c5a0d3e034834e854701a4151c62d05450c9e03483278c5a0c9a417c62d19dd206e3168cf08047008c68747ed804634320fec1fd159d0bce17987ed8d662b3a3f0c4470fc30f1c3f0c32315a1102656784098ede10223cacacd0f2b04743cac8730f2b2b743cac9bf108112ee25d8ae4878702fc1e1c5fd04610d1e15b834795ce0d1e4078347900e0d1e568834787862b4a08cc1190f290d0e101834384f20112006cac9001b0dac006c343001b0d1c00647df8862183a125c24b02191f660608aca8faf07d43a447d3835a1f4e13987d394be0fca278c44709e313d4278c75109e31064278c1e10bad119623284f189e21f4e44d85988f731c7c3dcc71515d51e5e044879787c205123bfc08b0eff16ec3bfc58b02890f9656d83e58b221f7a096c12d07c91d9e56987678eea1d9e5bb877c8e07210456446fd907a0a52213c46f084f109c253406d80da1bf63b78ace8db3194c36cc38b06cf1b542e9435d8866128216cca5914f5080e10182d98e062b4a00fc023003f0d9c00fcd13003f007c16cccfb05b32cc467e40f180d203c607882d9992e0b6664a82d985b20d7236ace910dab221c74946d39dca1b4e36986d595b61b5677383ba8da73b94369c6211dcd1a2e7ac868b87c63d5a011c0230c5b3394316c6b919cd01a65e4806980d218b656d862d8b3e2f1a034cbc900d32b2c034c069178d007e686801e86bb18ac1ae44ed8f7213b62768ada8b1f1d8443e456b877214720eec9ab03bb1fbc0eec3a703b915061db854189721aba242c5910ad5101e5a484fe87a307ec1e8431f830a08f2179c6b505e71504199428d9c660a361798e348517063c20f41af878e06ba10cc0891591085e1468ad2835f20cc18840558432085a013c02700ab07bc02ac1f500ab2b2c02ac31f00ab01540d7c81f035f26ac0d7c9bb035f2b940d7c28b035f17240d7ca6d035f001c0d7c2d3035f06bc203cad1080f0f1c20341af959606be05d81af8b9206be57281af860a06be36281af835e12165288485886a121656984858eb612160fb8485876e0a32145cae50517009c145c9bb051726ac145cacb051707bc145c81f051707d4145c28b090b2b44242c3c7080f1c34203c233080f10d4175428b95ca0a2e013828b93760a2e4d5828b95960a2e0f7828b903e0a2e05d828b83ea0a2e182828b8516101e3f7840785ea101e0d784078e1a101e247830685172b94145c30505172b2c145c81f051702ec145c28b080f1fd4203c1af080f10d4203c75b080f0ee4203c3b7080f2b6c203c233080f1b44203c17b080f1b54203c179080f1d2c203c08b080f101c242c3d7090b216c242c6df090b07ec1324407824a101e0a78407823a1df20d7cacb035f1c140d7c05b035f217c0d7c111035f2b240d7c0d7035f2b7c0d7c85b035d0a2e107828b888e0a2e152828b95a60a2e3c4828b8e320a2e436839a80ab0c7c02acacb00ab02ec02ac02700ab07bc02ac1f500ab0a2c02acae500ab26ac02ac9bb00ab1fbc02ac56700ab0154203c975080f089c203c225080f2b24203c85f080f1ad43874055896201562e4805580aa101e16984079596101e05d840783de101e2038485842e12165688485878e1a2a203c1ef080f07d4203c45d080f1c34203c6dd080d117635c845d8d6608ea203cacb080f1c14203c70d080f016c203c6e5080f13cc203c4e70621085e25b8217843a085e10b84078b92101e203845d84761176569845d94a205621e8c0d704c10cc60ea8ad285170c7c145c28b066312c4572428b804e0a2e0f7828b8d520a2e108828b841e0a2e0f4828b95960a2e05d828b83ea0a2e572828b89720a2e2b3828b8b920a2e02a828b85a60a2e198828b886a0a2e09b828b85160f461e8845d87ae117642d845d88ba12165688485878e121611984858e1e1216112848590be2b2222ec4b908bb2b2c22ec6df08bb07ec22ec7cb08bb043422ecadb08bb139c22ec23308bb1b4413043d181160f46334814486632b94198c4b906631aa4198c211066307a4198cacb066302ec198c61106631c34198c6d90663016c198c6d106631b54198c179066301cc198c3d7066313cc198cad106631d2c198c4e706630cc41e8c21d06210cc604583318b920cc65728331828a0cc60a783318b6e0cc608e833195920cc6569833194a209d2145c41105171d2c145cad30517189c145c11d05150c7e4df8adc85eb2b9417ac43505eb25d4175c8670eb50b2627982c982220b2604982c9808609c20eec1790e9505060a08ae682bb15cc0aec56b02bb05740eec1dd03590b1e271832483fb0324118419795ba065e138819790b6065e198835482ff318c242416f85d600ba0aac57102ab05542b541138a7e1472025c16f009705c420c4027936a009e013804b88ba012e572804b8da6012e219804b894e012e565804b85ca012e258804b89fe) (ReplayFast.packedGroup 6 0x2b2a1f4cacb07d308941f4c05b07d32b241f4c4f307d3227c1f4c16315990e4e113885085f31ba417cc17b046505a60b482f995ce0be65568ade82d32b940b4c01502d326d40b4c9bf02d326ac0b4c9bb02d3270c0b4cadd02d305a417cc30105f3109c17cc2f9072712dc1c9c41d07270a6c1c9c6e908990be64d582f9802a0be617c8393874e0e4e17a8aca85f32b9417cc01505f310d417cc9b505f326fc17cc9ab05f326ec17cc9c305f313fc17cc4cd05f32b7417cc16905f30c0417cc42705f314fc17ccad105f30be41c9cadf07272b0c1c9416995ca05a600a8169886a05a64da8169937e05a64d58169937605a64e1816995ba05a61f48169878e05a621381698fda05a620e8169896e05a627f81698a7e05a635c816985f205a60f7816995be05a6561816982d20b7217cc43505f31d6c17cc3c705f32b2c17cc3b905f32b6c17ccadf05f308cc17ccac305f307d417cc16d05b90a2e17c828a8d731ae4418c6b51063107c418c2f915911fb64da87ed93561fb64e187ed937e1fb656e87ed95ca1fb600a87ed93761fb61f487ed878e1fb621387ed85361fb6374844d886a113656d844d889a1fb628e87ed8a7e1fb634d8aca8bcb1794565469b90621a6e0b682e0889b0ee45654427886a109e25384278952109e0fa842783de1a6a1f4c43507d32b441f4c42507d313341f4c2af07d314741f4c4ff07d30c441f4c07907d3024c1f4c4b707d307ec1f4c27107d305641f4caad15bd00564d5801593760056537801595ca0056565801595be0056556801595ce005600a83e9878e0fa618083e995a20fa621283e9899a0fa615783e986220fa617e83e98a820fa636f83e982b20f9621483e5896e13fa0acc1f902b32b9c0acc4cd02b305641f2c0a708190bf656782fd8d660bf61898736802b2b7c00acac3002b005417ec8d105fb05a443241838e26060e1f2808185fa2b2200acadf002b2ab400acae7002b2b0c00acacb002b26d400ac9bf002b270c00aca6f002b2b9400acadd002b016c00ac44d002b07bc00ac433002b0d7400ac427002b009400ac4a7002b0dac00ac373002b2b6c00ac467002b11e400ac591002b2b2400ac8db002b060c00ac3fd002b074400ac061002b0054040c27d01030be4040c02f01032354040c08107d30fa43f6c15f15d1113656f844d82d2113234ac84f0e5915ae218856a8d1f34b4347c7231a5511364d5844d93761136440844d8fda113656f844d91821136078844d90361136684844d9a4a1136689844d9a3e113669f844d889a1a3e565868f80b61a3e4da868f955a1a3e573868f94e61a3e7d5868f95ca1a3e1c8868f8b2a1a3e7cb868f8d3a1a3e45a868f95861a3e706868f937e1a3e4e1868f94de1a3e56e868f89da1a3e749868f91b21a3e1dc868f876e1a3e1d8868f95b61a3e72f868f9e321a3e027868f8b221a3e564868f91b61a3e088868f87d21a3e394868f83ea1a3e1e6868f84661a3e6a1868f9b261a3e35c868f8e721a3e1d3868f8b9e1a3e347869587fa1a56696869580821a5669c86958c121a5613886958b9a1a5619a86959b161a566d1869590ae1a56249869595a61a566e98695910a1a566c386959b3e1a5632786958c761a5600586958c8e1a5634a88dd8582237634c88dd9c82237672b88dd9ce2237674488dd8cb2237646688dd9d7a237632b88dd9d0a237673688dd9ca6237671f88dd8576237632188dd8c6a23766d588dd855e0c1a466cebf119b10bc466c3871199215e42b8e4687d32b3c1f4c6b307d30f341f4c2dd07d30abc1f4c2a907d30fa456848db817e236e060830a91b32b2c46cc05b11b313cc46cc0bf11b30c2c46cc89b11b30ea446ccadb11b307d401248d7844a2b2246acac911ab060c46ac05711ab030446ac3fd11ab018446ac41d11ab12dc0e048d38156234e050856491a31c1c468cb750e111fee3fd828290af215c72241fd95a207f623388d0830f2b3c0c3c18703f9234620e88d1834223460fc8310919f058c013489f959e227e361889f8bfa1c6a276c89f09db13b456440b7816e09c2466cf210ce5232e34282dc91932b9c464ca510fed186602b86188e4b2b3c392c6c30e4b17f439248c795be231e15788c7918a231e0b482dc8dff1bfc56648c58d0a2b7a3d4cd7b0f5335f43d4c7a9118b1dec56948c39a5a230e69581d98e4607660ec8ad2918305a465f435d83de0d7245fcae7117f0abc36244d18846134626884fe8be308a42f8c5f10aed1a8645586a0890f111c243c6cf090f0a94243c789090f121c56948bd855e22ee5568ae691731acc44648b788661d6a45acf6d116b10b434048b3930222ce500829490a7391c429c8531c8922b63c488ad8d5a22b6126875691271c14449c74911272604449c975112709b42fd489194f6224653b889190b2224650087e087d30fa4569488d83ea22360f78704911707bc172487d854a0b9243dc08b0e8121e604488798b4621b64df8adc90cf2b4c433c76f0741214653788518fde21460bd8736907b022c2d147a38dd21c42369c4bb0da712c453b46a188b62b72345c8010d17201c345cad10cf31334573464d8f4608ea251c4a30c9b1284326c459083904b61f184a080bf017c096462d959618b602c852e80d301a432645498d16152636986a089c31b4c270c68b0a910c36369830d8d16)) (q (ReplayFast.packedGroup 6 0x227644e8ace8f5b203c3d648b38bba2b3a417c82f15cd1ff605d87fc875f0ebc56743e587ca2b92249c49315a920de35e88b28f2f1e5c56643bf877e2b3a031c1f100c5102e4da840a86af0d5c57247b18f761ec2418c6bd106d031e0638830872711641c9481d83ea2072439c87315992306286852c916f1724540482d9cd220b6735882d905a3982449c4cd111b100427e482f857a20ba442c4cd095d20de4dc8837906e22ca3b5ce530ed7393c3b5ce6d0ed739a43b5ce8b009d0fde48883f68b7313b42dcc5b915b907d63b581f583ea2b52200c4bb080116c638585b18b2e16c2432c3f915b921466bd8851840635f2331cacd0cc5024e279809381260442418c3b7106312e41cb47fd959e1ff605f87fd81721ff63fe871a905f13341cf482d9cbe20b645085c4809f3a1c027c38f009f05e402747fb88f22ba23f6c7e70e911f7e0458740809f22d4027c04f0fbf3af446646ff937e29ea37dc08b0e8517be0a985ee826b047c09a4699871e1a6646686999d7a05e632b8179871a05e636a8e8082eb05d40bcc1790e9107560ea839c8b3f05ec141456b95a615ae528875488872b4c221ca510df511063f78441850611065268a7e880722dc572430b807e09c217ec56b15c90be60fa82f9905a1ca20f0cae503c30ee43ef41bf8e9e06fe0f087508297022c0a5c08902971d040a5c6c91591048e5668123828a048e0a6812387be0472084cacb0213016c08440918eb6024604884fe80fb00540134067912608ca030c68515bd0066568801995ce006615780199596006600c806183ea01863b0806182da0b7200cc061003326d400cc9bf0033270c00cc9bb003326ac00ccacb00332b3c00cc6b300332b4400ccae70033133400cc2af00332b7400cc01900cf10d4033c43300cf10c4033c42900cf1c14033c70d00cf2b6c033c59f00cf1644033c30100cf06bc033cac900cf0bf4033c44100cf0c4c033c4ab00cf100c033c4fd00cf0edc033c6df00cf01f4033c067024701741fe4019959e0066359801995a200662668019855e006656e801983fa006617e80198e6e00661858019860200662938019817e006600c812383de048e1e682f880332b2c00cc0e50033035c00cc0db00330064091c0250247129c091c4a102472b6c091c479024711dc091c373024708cc091c5a90247231c091c1bf02472b34091c1630247216c091c823024713cc091c14b02470edc0914035808200d20fec40309fd01860308aca80fb103403ec0a702810186030807d95a201f6573807d899a01f600a807d80fa07f625c81fd876e07f628181fd886a07f621881fd95b607f62c881fd919e07f635a81fd911a1bfa03ec06100fb2b4403ecae700fb133403ec2af00fb26d403ec9bf00fb2b7403ec9c300fb26ec03ec9ab00fb110c03ec6df00fb097403ec26100fb0c0403ec1fb00fb07e403ec27100fb0ec403ec07d03fb2b440fec4cd03fb0abc0fec1fd0d33107434cc36f0d332b6c34cc5910d331a643f6c4350a391a6635a870888872b44221cae708871334221c2af088726d4221c9ab088726ec221c9c308870054221c0610887110c34cc6b50d33029c34cc39f0d332b4434ccae70d33133434cc2af0d331a643f6c15907c91a665688699899a1a66157869986221a66180869987ca1a665688699899a1a66157869983fa1a6620e869985361a6634c87ed95b615aa34cc5910fd9110e35a844395a2110e5738443899a110e15784438a26110e2e4844388861a662b386998d321fee0fe87fb881a1fee0ac87fb835e1fee14d87fb84c21fee27e87fb87721fee07c87fb81ea1fee56d87fb90be1fb637487088d3313341f2444395a2110e5738443899a110e36f844384c2110e0fd844383f2110e1388443881a110e1d8807d885201f625b850280c326ac030c9bb00c32b44030cae700c30abc030c4cd00c326d4030c9c300c326fc030cadd00c32b24030c39300c307f4030cacb00c30894030c0c100c3018403ec40d00fb050403ec0a700fb005403ec5c900fb110c03ec54100fb2b2c03ecad100fb1b7c03ec25d00fb098403ec30100fb07ec03ec8d100fb09c403ec59f00f9110e5688443899a110e21a84438ace13fa030cac900c32b44030c29b00c307e4030c18500c31ba4030c1af00c30c44030c8d100c30184221c59f07f90dbe1b78443886212a2217c699085f3a24217c659085f3afc217ce85085f195c217cebd085f10bc221ce810887194c221cebb08871014221c4430fdb3c6479041fd95a207f626681fd83de07f621981fd83fa129a14ec2f7053904c663e813198f604c6325813182622b4a35cc27d0d73108c35cc4c909fd0e763d5839d91860e72163c641058f0da4163cdd5058f160c163c68f058d04ce63e8133826631ea226cf1f084f10e47b3401b9592006e33e801b803611121f4cc4707d30364624437186e220ba1c9c429072712dc14541698ff62b4a089c113095100564da8015937e00564d5801593860056537801595ca005656e8015802a05a60b48393959e0e4e18583938d660e4e05f839387260fa656f83e995860fa655683e995ce0fa621383e985f20fa60f783e8884f07d41f4c02507d32b6c1f4c6e907d31dc41f4cad107d30abc17142f995ba0be656782f98d660be639b82f985f20fa638783e995b60fa61f484278772) (q (ReplayFast.packedGroup 6 0x5660b2815995960566566815995ca05662318159886a056621981598852056621881598e1a056638281598b86056656d81598602056630f815995a2056627581598f0a05660d781598f5a0562231cacd08c702ec231cae508c713fc231c75b08c70244231c68b08c70edc231c66315a504ae0678ad2816b047c05ac873016b051c05ac0b510b5047e566811f823e04ae095846390b6118e138846380f6051221cc3b91595033e56680cf819e10e642d843987ba10e605a866282e71ab43eb41438976050e57281438872050e3ad814395be050e56581438772050e56d81438c42050e0a181738d0a05ce56a8173896605ce15281738f3e05ce3c7817389fe05ce24181738e9e05ce5688173850e05ce0fa817382ca05ce249817395ce05ce34181738cee05ce3d281738dae05ce0b98463955a0d7a21cc14308732b7c21cc68508732b5421cc4b308730a9421ccad108730a1c21cc1f50873059421cc49308732b9c21ccacb08731a0c21cc67708731e9421cc79f087312ec21cc4350873125421cc1ef0873078421cc49d0873126c21cc3cd0873123421ccadb0873118c21cc4390beb05cc2facaad06bd05ce36e81738db605ce29e8173898a05ce3a081738e9605ce10d83c0828705940a1c14302e707d40b9c72902e71a1456f4143828605ce56a81738d0a2b7a0a1c7a502871e7c0a1c4bb02871e3c0a1c5f50287086c0a1ca6902871d540a1c4190287050c0b9c25b02e705cc370c65d0dc32b7c370c2870dc31a0c370c4b30dc32b2c370cad30dc307bc370c1e10dc31044370cadb0dc31c54370c8710dc308cc370cad10dc31b84433c2af10cf2bac433cae710cf246c456478f82ca1e3e4148679888e0b822fac7a50beb1e7c2fac7410beb19742facadf0beb1a142fac4b30beb111c2fac4190beb17242faca6b0beb299400344f595a613d622384f589ea17d636784188b4f136c2d3c5870b4f089456545a59402169622385a58b4e16963a885a5849a169602285a594d21696532889089572b4c255ca590be9121e24583c994ae0f2652883c98cf20f2212cc16504b31e9412cc259090f2b24243c4c1090f07d4243c7610e510dce08e837384e20dce5698373823e09fe528827f900e106212ccadf04b312ec12cc79f04b31e9412cca0304b3096413fcad104ff12ac13fc16504ff26fc13fc27f06e72b541b9c72906e722641b9c2e106e70dcc243c1f5090f2074243cae7090f111c243c6cf090f0a94243c4c3090f0534243caad090f0e84243427f95ca09fe0b2827f8d0a09fe5b9827f959a09fe565827f860a09fe46f827f829a09fe0a2827f814609fe3b0827f80ee09fe21a827f89fe09fe3ad827f890609fe266827f876e09fe573827f823a09fe138827f95a609fe001827f900e232212cc79f04b31e9412ccadf04b312ac12cc4bb04b3280412cc16504b326fc12cc25904ff1a1413fcacd04ff237c13fc14d04ff051413fc76104ff028c13fcacb04ff2b9413fc74904ff01dc13fc43504ff1d6c13fc09104ff0edc13fc3b904ff047413fc3ad04ff2b6c13fcad304ff015c13fc72110e1096625d82598f3e09663d2825994060966500825995be096612c827f937e09fe255827f82ca09fe56a827f8e5209fe0fa827f8fae09fe40e827f85c209fe1b9827f898609fe0a6827f888e09fe2d2827f892609fe13f878f95ce1e3e556878f8f1e219e53580068f1f05343c7c0a30f1f2b343c7ca7b0f1f0f7c3c745a5829a16964df85a59402169650185a595a6169643385a587da169646c85a594ca16962d288dd84e62376512848a91b3053446cc86711b3280c46cc48711b3172446cca6b000d121e0a684878146121e566848794f6121e2d2848787be121e1398487853e236212cc9bf04b312ac12cc16504b30964243cad5090f1ca4243c899090f0b84243c1f5090f2074243cae7090f111c243c6cf090f0a94243c48711bb130c46ec14d11bb2ab446ec5a510b90966255825982ca0966342825991be096646e82598a42096612c84fc91bf022c2d148dd9596237657288dd8772237656d88dd876e237656688dd860a23760a688dd828a237605188dd823a23761d688dd95a6237602d88dd80ae237640088dd8ec2237a03bc0a300ef2b2c03bc4e100ef237403bc07709e5237e11988df8e0a237e03388df844e237e21a88df808a237e048811c816f034405b416582ca2b2a46ecacb11bb13841d648db899613f246cc14d11b32b3446cc12311b309c446cc11f08311e3e0a6878f893e1e3e565878f875a1e3e270878f886a1e3e10a878f85ea1e3e048878f824601121b9cad506e70dcc3c7c7290f1f07d43c748d5899e23561d884fc8b1309bc2c448c7918e2b42328c5070ca3144432848c78c3a169a40dcad310370fb440dc5d710371e0c40dcb7b0ef91dfe2db877e8e730fb43a144ab89562b2a365c4f505c11b1e0f78728875b04441d6c093061502be05783ac89c3015c270c05b0e0910de21b8f6488cb16e427044398c42119213ac27515c90a9e39c82a6858710e4161402380463492343c0231a4503c6078881a84f7311c13dcc4904f7222413dc27b15a10dce0b68aca83231b2c0c8cac9032306441b9c6c7159d05960b28373959a0dce343837382da2b52006c37300191f4e3e98ae690ff21fc5664323888e0c8a3bfc77f1599) (ReplayFast.packedGroup 6 0x2394193c4ed064d0c962768324803f007c346c4ed0d19174627685d1803e1742480c4ed1b0923fe1468e3c91fb238475d4023804634f2078c0f11a1523ee0118d3e91f313b46c348f789da362247ac28d1c7d23ce1468e4091e3238475e48ef91c23afa466c0f11a11219e200886789621cda32ac4010cab12c43e24407880e13f2303cc7d0c0f04a432a40b18162181a2a4c8e10a9339642a4ce550a9339cc2a4ce890a9319642a4c2e70a9323342a4c54910cf3af4433c12b10cd14ae266831086b70d6c295c52b11db0dac41142ef83ee0bba475c88915951a96352831091cf311c473cb211891236672788d99cd21a6647086988ccf093c33346d98c021b6242ac0f110ab239442ac4ed10ab0a3442ac8e110ab342442acd1f10ab34e442ac5cd10ab361c42acd9f10ab18d442ac35910ab112c42ac37110ab341442acd1b10ab34d442ac5cb10ab361442acd9b10ab18c442ac37f10ab0aec42ace3f10ab2b4c42acdd510ab04a442ac64110ab00a442ac2b910ab0ab442ace3d10ab0d8c42ace5510ab138c42ace6d10ab0c9442ace8b10ab160c42ac2e710ab0d8442ac2ab10ab39a434cce870d31214656688518b7e19b2415c9b510572afc53d47a988221ea65b6874881ef03dc568468787da1a1e42a87b88b7320ac46c401f8046007e6a1801e804703c4011c0230b7334242dcc5b90d0f2b44343c6870f53068c68945b981e216e601185b98b1a3422276c7a909db2144567428d8b720a3656d828d89da0a361468adc81e303c4472c165197d1f1656787c58d6602122bfc8e10aff2b3c2bfc7a90aff36442bfcd350aff0cf42bfcd870aff367c2bfc6350aff190c2bfc2bb0aff38fc2bfc5490aff38f42bfc2b90aff19042bfc4e30aff18c42bfc3290f890a362bf828d851a2b22471c8b50d391aae4d586ab94ae29ea2f9cacf0be71aac2f948a195a622863b788a18bae10623aec6d70ebb1d74387401d8cfa007600e844490873c1c421c3f71e11195632a8ad28f9b39643e6ce710f9b39cc3e6ce5f0f9b2284729444d870e113633f844d9e421132366ca590d9b293c3e6433b94020cee366833a8103210c04046c98b6e1b26364874091c33adc470c3771d69237e35988df84b6170a46ec44711bb1b3c1f948d9888e0b723e3c7650e811afe4558ada881f08f438142578e0a095e3e382578322095e35f82578d76095e1e382578462095e20782578802095a456c401115b12c453b435d86ee0d722bcc57915a1229624188a5886a13fa44ac895114b2d9c35148958e8a22563a0889584420fb212bca7704af095c53e42bf8d760afe2f682be9117016c565486f83ea21be3b48728878b022c1e2c5b7078b0f140a248679c9e219e32b88679cde3a12412c4350eb51fee56687fb81720512310c89515a90ef631083bc8f4b0abc4524785958629da30cc61915950cde56983379ba60cde347833689eb13d4565426984d609a613487548e0712c457245a595a2169613285a59676097a0a0c5050281068656881a1862206860d085a5834e1c322a7c5bf15b9096e3a0825b84b61d2a185c0a90617026418542bf8ef21eca15bc2bf056f0adc2a7cad10a9f209457344f580ae13ca0a5c08902972b240a5c08b02971ac40a5c14b09eb0fb43a244c183221306359823a868f0b4c1a3c1f5068f0d1c18d41df81ce077e0ef84c190de2b4225dcac314f5115e076845788ae12ee1f184bb8976130626084f589ea153e05a8a7689eb2b0c56f44c188b2130656e84c18b76130656484c18b7e130656684c181da061a25dc76109771d0425dc2f309772b3425dc68515bd128e23b87fa86eb1fc41ba44638ec20c6a1e4c6b509810ece02b83b380ca0ece3818ada86ef0ecc1bb4095883a02560a08095812a153a1b9c4a306e710741b9cb4d094d09fe200871a84b307fc11e415982c61ca20a1cae7028701140a1c9cb0b0904f6147813d81960a42095ce610257228472f411b84fe2b4a08ac7690fbd02d60ac80b5828602d656680b584b202d656e80b582ca02d657280b58f4a02d63cf80b5897602d650080b58f0a02d63ef80b5822a02d656a80b58e5202d63c780b583de02d608d80b5816a04ae21a812b886204ae565812b95b604ae05d812b8b2204ae439812b828a04ae03b8ac8816b2b3405acae5016b13fc05ac75b016b024405ac483016b033c05acad3016b0f2405ac0b50831046e3ef811b8e0a046e387811b886a046e113811b8122046e351812a822b1e9408ac165022b096408acadd022b050c08ac159022b12ec08ac79f022b1e1408acadf022b2b3408ac7df022b2b9408acb73022b19ec08ac691022b2b2c08ac0bb022b21cc08ac145022b0f5c08ac3e1022b0f7408ac3ad022b29ec08ac05b022b1d2408ac867022b10cc08ac091022b014408ac4ff022b1d6c08ac463022b018c08ac0cf022b216c08ac373022b120c08ac11f022b0c6c08acad3022b045408dc11b027b2b9c09ec88b027b07bc09ec3ff027b169409ec2b3027b13d409ec13d115b2ba4456c0010f71219e03387ad83c22b6a3c2c1650f0b07d43c2c7610e511d3e566874f81761d3e1db87ae8dc32b4c370c20d0beb295c0224159843605660a18159959a056612c815982ca05663d28159897605665378159804e056656a815995ba05664d581598ec2056618d8159868e)))) (q (q (ReplayFast.packedGroup 6 0x25163638ad4907320e456749178cb21942480c8010635194e6cd86539a36194a235c46b04f923fe73888ff8f9a3982194c329120123ce21a88f3886618320cfc1ad033d23a65278a7a91070f5c56e46d990661c2232cc65911dd0b0616088f28a9339a448b444d867215220bcc179089b1b6422647439e0e1d0e784874392461d0e48e8aea8d7f24a427144498892318a2d5c7490b571a8c35f43c1878216ae2d587428897112c47946d581ca220a337c1810cdf07fc11d409791d2025a173c66f05cf0b9c36ac6d51d1123d656e88f59d262512424c84911eb09cc470cc4711c31874624484d82721c4235fc627051d194e69a890c8ca30aac328c68d0ca339bc328ce870ca33a04328c1790ca3194c226c8f1089b23f422640878322021e3bf874080c7021c03142c39a860b0e26f82c28c370b1430dc2710c37194410b461788721bca2e5c93d029908ae1158ada8897191c16042bb949a29ea15cc0230573173c15cc8f70573368c15cc01f057318e415cc3830573002c15cc8cd057318ac15cc44b05730dc415ccd050573348415ccd390573173415cc8f90573367c15cc6350573190c15cc2bb057323d415cce59057318fc15ccd1b057334d415cc5cb0573240415ccd9b057318c415cc64105730ae430bc8ff0c2f395430bc5490c2f39cc30bc9210c2f0d8430bc5830c2f0c9430bc4e30c2f0d8c30bc2ad0c2f00a430bcc470c2f312430bc6170c37186c1e544ed890213b61fc8adc80e32b2c038c071109912f656a84bd8ec20c6a0eec70503bb1c3c0eec22703b90bbe1778ace88bf12f4118439995be0e661de839987720e6635f873082a70ab40a9c2b902a70d8c0a9c8ff02a7138c0a9ce5502a50a3673d828c82b7056c47041578046055e2e7815791ee055e46681578c56055e225815786e2055e68281579a42055e69c81578b9a055e47c81579b4a055e63181578892055e156815786c6055e68e81579a6a055e2e581579202055e6d081578c76055e32381578582055e47981579596055e2718157864a055e6ce81578c6e055e32181578576055e47a81578a92055e47f81578572055e32081578c62055e22f8157911236aa0a8c15102af055c3a3430d9d220c3604f830c85e3164427642d585aa0bc6178839882df01640b740a98152252e1cc894b8196252e050814881530274054c0a902910f461e88ad0909b0ec442648b795aa22de56588b7800e22de46788b689030c1433140179d26005e33780178902005e340801795ba005e30480169293112c1b849479356251e5348168845722bc115c3a3045708ac395c72b128f2d8c38b4945866a15224a0cadd128326fc420430d9cf215220a9c9411241046e569811b95ce046e0a9811a802f005c186c30d04f924264848362928719044a1cd1b128718c44a1cd35128724346cd4941925e0d8249bc335122503a662380e9989203a60748936927f1e5c564403f807e216a2bbcae70aef06b42bb44fb89a613ea411c5ed15910b0e2e582c392020b0e6cd82c2897726fc25d47278e4e34aa2bbcae70aef15dc411c7591047293c411ca2104e51586565856180a2158606f811088ff158423fc20b0e6d11f623e847f88fe208a476c3cf11db12a4476c1eb11d924f61d8893d876e0472464cacb119313d4464c05711930edc1d6415382a6232249dc4a712770f8c3c2493988f224e623b8822926f311c49bcc49126f212449bc3e90b4124d630489358006210a499c04904e116262c4874c92631ba4276492d925a0d82497c3250b0524b6416858292570dc4495c44b12570d94495cc971257192c01446578cae23c2494c2ad06c521364268aca88270bdc209407989fe01e603c851c924f346c48940cd8c6a244a00bce93002f2b7400bc0cd002f0ce400bc481002d0dfe1bf88d8924b03ec01747a987da1ea2413c82711fd082610482708cfb2b9c33ecaad1191005e2a4868080232b24008c445002319f4008c011002f005c57449218556248673789218d1a245e7458916803b0074564491991fe246668d8919866e0ae248bc2e70d3119fe2188ae488f7194c47e4387949e1bfa161cf6d058718c4161c64105870ae4161c8ff0587393c161ce6905873a1c161c17905871a64161c38f058723c4161c681058723bc161c38705873d8c161cf6105873c84161c47b05870b0c33fc7ab0cff3c7c33fc4e30cff19fc48bc325122f23f448bc583122f1b6448bc3610b89238e47185949227190c489c8d908c9244632188d9857623d2009cadb0027397c009c01311b1239657288e5899a07f209acc7d026b04d463d48d99cda23620ebc2b911c9074e0eb81d2921b172c480490b8c86242e320890b8576242e15c890b91ea2392484c0290559075669681d583aa34aa483c4e70aa92416266851c92070ae447f41d383a62ba2472c8ff0a91238608b814c88eb1b3c23ac2a908e9181e3038c7a905b138c192457f899a07f2276c3c70e210a36146857e866f13b419b468d851a20b21b8c8e506e110be470842e858f13b4163446589da11964708464861b238418640f389da03ce47280f3851a03ca1bec8e506f90e26470838885bf239416f42ad91ca0ab22e2c28d0b8919c6470867085570a34155445f89da117e472845e86db23941b6434f91ca0d3e276834e854713b4151c8e50545002e146800a864f) (ReplayFast.packedGroup 6 0x2a457240cf91c62b9a054c0cf0153045c0544285893a13fa08bcacf022f2b5408bc117050b059401342778f2609de13e8277889a1a0208bc0cf022f2b4408bc165022f2b5408bc307022f1b3c53d40cf819e045e3b08116831310e40c4c4310eb5045e067811783ea045e0b28728819f0144067cacf019f045c067c801019f2b2c067c0bb019f0c6c067c165019f009c067c685019f0624067c741019f0a5c067c749019f022c067c721019f0534067c145019f29dc067c0cf04ef2b2413bc61704af01dc12bc6e915b5062645682f2819f217c067c0cf04ad045e567811795aa045e08b8189804e06260b18aca822f001c08bc5c914f5033e10a85f880a30144067c9b5019f033c08bcad1022f2b4c08bcacb022f0ea408bc2ef022f10043c240cf80a2033e4da80cf95a6033e56780cf9596033e05d80cf822e033e02880cf8eda033e57280cf80a2033e0c480cf959e033e56580cf8176033e0b280cf832a033e56d80cf95a6033e08b80cf8d0a033e03180cf8cde033e13b80cf8636033e15b80cf901e033e13180cf8802033e0c380cf875e033e11b80cf9592033e0c880cf9282033e08a80cf90e6033e14280ce84ef2b4c13bcacf04ef062413bcacb04ef02ec13bc11704ef014413bc16504ef065413bcadb04ef20a413bc1ef04ef157413bc26304ef100413bc18704ef09dc56443a9959e0ea656583a98176045a165c3a315b506265728189959606260c482cb80b60b2e56982cb959e0b2e05d82cb822e0b2a175c4350eb50b2e18e82cb875213ca0c4cad303132b3c0c4cacb031302ec0c4c117031301440c4c18905970144165c9b50597100453b4189846206260c881898c1a06264798189930e0baa08bcacb022f2b3c08bcad5022f001c08bc163022f145c08bc027022f0c1c08bc279022f0e6c08bc4011501031615480c5856e031642c80c58e3a2b9a028cacf00a30144062c0bb15950146572805195a6014602880c595a2031608b80c5959e031628d80c589720316062818988020626462818982ca13b208bc2cb022f2b4c08bc051022f2b4408bc1c50af90146572805195a60146165805182ca0142031cacf00c70624031c4b7075d0146206805195aa01463428051832a014656d8051881a014623980519596014656780518cde0146219805188f601464228051875e01465648051831201464a08051879e0146031805190e601460908051822e014649e805188c6014602884f288f72b3c23dc46b026d11ce0b28472850b0a1404a447395aa11ce0fa8473959611ce56784738cde11ce0ca847395b611ce18d8473856e11ce40784738d0a11ce239847b908a11ee1d7847b959211ee0e1847b928211ee279847b927a21ca239c4b708e7159c239c46b08e7172404a446b880211ae25c846b87f211ae3318adc881b2b2c206c163081b0654206cadb081b2b3c206c1ef081b058c206c2e5081b1ca4206c8cf081b1034235cac904ef2b3c13bc68504ef1b4c13bc23704ef09dc235c873108111062008441896e110620e893a881b2b3c206c6d310890b2e56782cb8596103605d8aca87170f1c4084367871a0d9e1c583679e420d9e202834d88f60d361b3834c85972b2c165c2cb081b2b4c206cacf081b1fd4206c007081b09e4206c39b081b100445b42cb959e0b2e165840d81762b2a165cae505972b4c165c2cb07531d841d4c16507531a141d4cacb075324f41d4c873075305341d4cadd0753022c1d4c3f9075326fc1d4c7410753100419942cb81520b2e3b082cb95ca0b2e56782cb82ca0b2e34282cb821a0b2e27982cb95960b2e02d82cb85960ea620083a9896e0ea625c83a987f20ea656e83a990e60ea633183a986160ea626783a9826e0ea621a83a987521036382840d8c22103636e840d8982103635b840d888210360ff840d84ee10321ddc3bb0f0d11a61368a7a811b0534046c08d028902a63b080a888c711a4231cae908c711cc23540a9959e02a6054846381762b2a1ffc27107ff182447a401783f2005e0fd8016860b14dc28140a982ca02a633880a9959e02a656880a981520c16013830585f60c16573830587fe0c16182846394f6118e2e488be860b100453b40a982ca02a656780a995ca02a656880a98ce202a618280a9959602a60548463858a118a054c31b01532b3c054c68b0153201c054c685015319cc054cad101532b9c054c4cd01530f44054c0a904e119ce1db8673897213f2338cacf0ce32b44338cae50ce32b4c338c1f70ce30e6c338c4010ce312e4338c3f90ce32b74338c1650ce31a14240416f82de2b221c4c401071310d427f438587120e1214cc38905310e2e3388672869b0e2c47e402380460d32466c8fb0699173601185cc8b9f23ec2e640f181e234821b1c0f11a3d0ba64668d1e855b0ab417442df85be0d8a1c7c38f11dd0e361c688f0869b0d3447b45cd8b9e23da19ec33d11f10dc62e688f886cb0d941b8465f83ea197a13ac275159d13c62788ad289031204566435b86b62b72482c9bb128d025604a8ae68e9f0ec43a742f982ca0be2480c90115a919be3378ace8afb15f4567461782ca185a0adc15b159923764828ae48dc30abc46e446388c62b52363c89715a9079e0f386e08a831b1c56a43798a822b920b0c37706f1018e0b08062867726bc19d4407880e2b92412c4011049)) (q (ReplayFast.packedGroup 6 0x350c0acc7f502b30ad40acc1f302b301ac0acc49302b3318c0acce0d02b30e440accf9702b33eac0acc0cf02b3364c0acc55502b312a40acc08702b30fc40acc09d02b30ddc0acc3ef02b30b240acc71302b3000c0acc04902b301340acc3f702b301fc0acc83502b300c40acc18315b9049656781259596049605d8125821a0496568812595b6049606581258322049635b81258d5204960368125913a04961e381258dd2049642d81258ea6049638b81258e26049656e8125906a077a065c70501970a5c374409f9b26027e00f809f8c7a027e005809f8c86027e46c809f9cb2027e31f809f826a027e315809f83de027e689809f959e027e35a809f8d6e027e22e809f803a027e102809f8892027e138809f90b6027e1b2809f813e032e74880cb9a0a032e73c8926810f3c64043cf09010f374c043cad3010f1a3c043c5cd010f368c043c639010f191c043c2c1010f007c043c63d010f002c043c2e9010f34e4043c371010f367c043c635010f190c043c8d9010f3964043c63f010f1554043c4a9010f01bc043c09d010f0fd4043c1bb010f0fec043c92b010f0dec043cd05010f0584043cd1b010f0d24043c33f010f0cdc043ce93010f39e40eb406382b22b52028c4551181005e0b28017959e005e00b805195ca014625880519596014605d8051903e01461cd80518232014624f805180a2018e56a806380c6021e56e808786a6021e467874080c70594031cacf00c72b94031cacb00c70144031c30700c7005c031c72900c72b54031c4b100c702ec031c81f00c70f84031c45b024901465678051802e01460b2805195ca014656580518962014605d8051823201462ef80518736014640f80518d0a01460cd8051811601460438051830e0146028806380c6032e0ca80cb9592032e56d80cb81962502043cacf010f005c043cae5010f12c4043cacb010f02ec043c165010f0464043c39b010f1a14043c19b010f022c043c49f010f207c043c08703872b740e1c9bf0e81021e56780878962021e05d808782ca021e1cd80878336021e0458087893e021e40f80878f2e021e564808790be021e0ee8086833705140cdc14d03370f640cdc3df03350466565811991aa2b92065c119019721bc065411995ca046621981198302046627f811982320f3a065c9b50e8101465678051802e01465728051896201460c38051959201460b280519596014605d8051875e01460ca8051846e01460e1805195b6014602880cb876e032e16480cb9282032e00b80cb87b2032e56780cb95ca032e25880cb82ca032e4a280cb8302032e34280ca86af26ec1abc9ab05050d4e2b6835387be0d4e2df835381160d4e2b68353829a0d4e1ec819a85df170456742df8d6a0b7e2dd874085570b7c155c92d05550ade44b8ad483a302642aa416f82de2b720ddcc47037731240ddc3e9101104965678125873604961018125888e0496296812586a6049613c8125804e049620c8125903a04920a4c6750c5d032e065814883331ad40ccc3c50e8106061f0818188b614b2043c0870461045e3a08117863a1dfa08ac2ab0d1902a634380a990960fb200bc0a9002f2b9400bc433002d01462f08aca802f045c00bc761002f2b3c00bc115002f2b9400bc01700a313fc028c0510303045c0c0c68b03032b2c0c0c8cf0635005e00b81818ec2045a00bcacf002f2b9400bc017030304540c0c0a9030301440c0c117030326d40c0cacb03030adc0c0c441030306040ccc1bb03332b440ccc4cd033323740ccc1f9033306640e8c25f03a303f40e841bb80a206ee48081bb822a06ee56781bb919e2b2a00bc0a9002f07bc00bc1f5002f2b9400bc051002f045c00bc017037713fc0ddc68b0635005e0b2801795ca005e56780178972005e6c9801780a2005e34780178152005e08a8017936a005e6a180178b9a005e6d180179eda005e4df801783de005e70580179f2e005e08b80179f56005e1c88017803e005e565801798c6005e05d8017832a005e09b80179cbe005e09a80178c56005e15b801785de005e2ca80178d3a005e45a801786ae005e0d180179112005e01480179e32005e1b280179a0a005e07880179a72005e1b880179b3e005e31d80178706005e005801786e6005e6d680178c6a005e1c080178582005e34b80178d0a005e6d680178346005e0ca80179cbe005e56d80179596005e56780178972005e25b80179b26005e64b801788d6005e49480179ba6005e68e80178c86005e19b801791b2005e48180178f9a005e1ff8017802e06ee06b81bb822206ee0dd85a486e702a41b9c1ef06e701441b9c1f512010d5e028835783ea0d5e054835783de0d5e4808ad085df2b3c177c05105df2b94177ca510acd0ade57382b794a2159a08ac117022b1d8408ac0a9022b2b9408ac117022b014408ac433022b0adc08ac4ff022b1a2c08ac11506350ade56782b7915a2b92115cadb045725b41154115959e0456054811595ca04560288115822e045615b811585de04560c38115959204565658115817604561ab811582c604561d7811580c6045656d8115928204562198115822a0dce17d8ae6822b2b3c08ac181022b064408ac39b022b024408ac373022b1da408ac1150753062c43a42ef959e0bbe4568ae4856f07bc054411782ca045e054811795aa045e0f787288153) (q (ReplayFast.packedGroup 6 0x1ba4037c27100df1d4c037c61d00df1854037c50b00df09cc037c71300df20d4037cadd00df0224037c18306a100465678011802e0046561801195aa00465728011896e004600a8011955a00465738011959600460b18011892600465698011957e004604380118332004670680119ba6004644c80119b5600466c980119a86004634780118b9a00466d180118c72004632380118582004600f80118c7a0046005801195a200462c6801180c600460f780119a26004617480119a7200461b880119b3e004631a80118c86004646c80119cb2004631f80118802004653c801194ae00462e480118972004605d8011826e004609a80118c5600463fa8011856a00460f9801180d600461c880119f2e00467d58011819e004617e801195b6004672f80119e3200463e6801185ce0046037801180b600460888011813e004622e8011874e004616480118086004642b80118c12004672980119cda004674580118d32004673480119c9e00464818011866e004668d80119a0a00461b280118892004600e8011802202ce20e80b387ce155204fcacf013f2b2c04fc0bb013f044404fc741013f207404fc56d013f053c04fc3ad013f02cc04fc30b013f0d5404fc4910aa901be00b806f958601be706806f959e01be572806f95aa01be556806f95ce01be565806f82c601be249806f9ba601be44c806f9b5601be6c9806f957e01be6a1806f95a601be347806f8b9a01be6d1806f8c7201be323806f858201be00f806f8c7a01be005806f95a201be2c6806f80c601be0f7806f9a2601be174806f9a7201be1b8806f9b3e01be31a806f8c8601be46c806f9cb201be31f806f85fa01be56d806f8f9a01be173806f9e3201be72f806f802a01be043806f833201be200806f94f201be52b806f897201be05d806f826e01be09a806f8c5601be3fa806f856a01be0f9806f80d601be1c8806f9f2e01be7d5806f819e01be065806f8d5201be22e806f874e01be374806f90ae01be729806f9cda01be745806f80de027e23b809f8a8e027e008809f9e0e027e224809f8d32027e1b2809f9cd2027e682809f9232393a037c01700df2b0c037ce0d00df2b3c037cae500df2b54037caad00df2b9c037c49300df374c037c89900df36ac037cd9300df2afc037cd4300df2b4c037c68f00df1734037cda300df18e4037c64700df0b04037cad100df1634037c2e900df34e4037c37100df367c037c63500df190c037c8d900df2b6c037c7cd00df397c037ce5300df39b4037ce8b00df007c037c63d00df002c037ce5900df18fc037c2e700df1474037cf1900df0eec037cac900df1004037c01500df29e4037c5c900df18ac037c4b900df3eac037cf9700df0e44037c59500df1a74037c55500df12a4037c06f013f0ddc04fc011013f1c4c04fc449013f0d9404fcd05013f346c04fc337013f240c04fce4f013f39a404fc04f013f24d404fc609013f20d404fc047013f0a2456e4087802e021e5618087959e021e572808795aa021e556808795ce021e565808782c6021e249808795a6021e2008087802a021e53c808794b2021e52b8087957e021e3fa8087888e021e031808783de021e44c80878176021e09b8087810e027e241809f89ce027e29f809f8bca027e089809f80b6027e1bb809f813e04961b7812580b2049656e812585be2b2204fcacf013f2b2c04fc0bb013f043404fcad1013f2b6c04fc125013f032c04fc50b013f1adc04fc781013f185404fc3c70ea5021e00b80879586021e7068087959e021e572808795aa021e556808795ce021e565808782c6021e24980879ba6021e44c80879b56021e6c98087957e021e6a18087896e021e56980878d1e021e2e680879b46021e31c80878c8e021e160808795a2021e2c6808780c6021e0f780879a26021e17480879a72021e1b880879b3e021e31a80878802021e00a808794f2021e2e480878972021e05d8087826e021e09a80878c56021e3fa8087856a021e0f980878722021e7cb80879f56021e067808785fa021e56d80879cbe021e78c808782b2021e02d80878b0e021e2cb80878b22021e5648087810e027e20e809f8a8e027e0c2809f9e0e027e11d809f813e058632f816191060b22043cad3010f350c043cc63010f2b2c043c555010f021c0b0c92302c324740b0c09d02c31ee40b0c2c902c313043a44159959e056600b815995ca0566561815995aa0566556815995ce056625b8159959605660b181599e32056655f815985fa056672f815995b605667068159892605666e98159913205666d581599b2605666a1815995a6056634781598b9a05666d181598c72056632381598582056656881598b1a0566031815983de0566689815985d2056669c815986e205666cf81598c6a05662008159802a056653c815994ae056605d8159826e05663fa8159897205661c881599f2e05667d58159819e056606581598322056635a81598d52056622e81598dd205660ac8161883a05862a381619e0e027a0accac902b3005c0accabf02b32b2c0accacf02b32b940accac302b32b540acc2fd02b32b6c0accaad02b32b9c0acc16302b314740acc3bb02b310040acc01502b329e40acc5c902b322640accad102b316340acc4b902b302ec0acc13702b304d40acc62b02b3018c0acc1ef02b3344c0accdab02b3) (ReplayFast.packedGroup 6 0x60e1dc8183886213da0b0c72b15b5056635d81598b2203ba03bc14d00ef01dc0a2414f9f5e167209ac20b15a5049615e8ae680cb2b2c032c06509e5044e2928a768023004456f410595ba04162dd87da81df261c30640cf8eb6033e08284fc819307743a040b3819e0e4204fc595072102763448390802f115c20f4011802e0046008809d955a2b9a008c011159501be743809880d734e4466403f9a0a03c2008c06b00232b3c008c03f00230044037c0bb00df08c4037c39b00df03bc037c05d00dd01fe1d888da80df1144031406b807e01ae2918010807f005c01fcac3007f00fc035c1650e51018e35c8ae4807f00fc031c01700c72b0c031c39100c73eac031cabf00c72ab4031cf9700c7033c031cae500c72b9c031c06300d7344c035c01100d707d4035c49500d713fc035c4cd00d70bcc035cad100d71634035cae500d72b3c035cad500d713fc035c4cd00d736ac035cad100d71324035c09100d71d6c035ce0d00d70f8c035cd9300d72b2c035cc6300d702ec035c7f500d70edc035c23100d70e6c035c2a900d7150c035cf1900d704d4035c0ef00d70174035cad300d7374c035cf0700d7200c03f403f802e00fe561803f807e01ae0b28728807f00fc035cac900d72b3c035c01700d72b0c035cad500d72b94035cacb00d7058c035c06b00db0ee4379406b802e01ae561806b95aa01ae556806b95ce01ae567806b959601ae3fa806b855201ae569806b802201ae1f1806b880201ae572806b82c601ae53c806b94ae01ae2e4806b855e01ae568806b892a01ae01f806b959201ae064806b826e01ae15a806b888e01ae0f6806b891201ae0fa806b897201ae031806b95b601ae035806d80da01be483861e80db2b2c036c05b00db0444036cad100db2b24036c3e300db027c036c30b00db2b74036c0b300db0644036c4c100db1bac036c06d00df0b24037c75100df0274037c3e700df038c03740b383ea02ce26180b3903a053204fcac9013f022404fc111013f0c2c04fc14f013f216c04fc34b006901fe748807f95ba01fe6a1807f8d1e01fe2e6807f9b4601fe31c807f8c8e01fe160807f898601fe3a0807f8e9201fe64b807f8b6a01fe38a82b8807f004401fc017007f0f8c01fcac3007f125401fcacf007f01fc01f408794b229e201fc6b5007f07d401fc5e7007f2b5401fcacb007f02ec01fc163007f04dc01fc7cb007f207401fc3c9007f066401fc14d007f00fc56e407f802201fe00b807f87c601fe0fa807f8d6a01fe561807f955a01fe573807f80c601fe56d807f8b2201fe382807f930201fe4ba807f8d4601fe569807f82ca124a031c01700c72b0c031cad500c707bc031c1650e51004600b80118022018e5568ae680232b2c008c01100c7005c031cac300c50046008807f813e01fe0f08aca8023027c008c01100ff02cc03fcadb00ff005c03fca7300ff2b5403fcae500ff07d403fcacb00ff01fc043c7f5010f13fc043c75b010f0244043c2a9010f021c56940b39586005a04fcacf013f004404fc4b115c90256138809583fe025204cc60106cd014e4d68053937a0f1a008c01700232b0c008c01100a707d4029c1650e51004600b801195860046008805380c62b2a008c0530023005c008c01101332b0c04ccad50133005403fcacf00ff2b5403fcae500ff0bcc03fc49b00ff10c403fcadb00ff10cc03fc43500ff2b2c03fc0bb00ff058c03fc23100ff0e6c03fc11900ff017403fc81d00ff1e3403fc70500ff222c03fc61f00ff044403fc3b700ff010c03fc65f032d014e00b80539586014e029807f83ea01fe0b2872880a7005c029c01100a72b0c029caad00a7014c03fc1650e51014e572805389ca014e2778053959e014e25c80538802014e218805395b6014e2198053886a014e56a8053891a014e00a805383da014e567805395ce014e53c80538b92014e029807f8aaa01fe15a807f85a201fe30f807f8e0a01fe565807f8bca01fe0c8807f8d6a01fe05d807f913a01fe564807f821a01fe026807f813201fe185807f84e201fe04e807f87ce01be03f814e8023005c008cac300232ab4008cae700232afc008c01100df13fc037c06f013f07d404fc017013f2ab404fcae7013f2b0c04fc09f01672b4c059c1650925027e00b809f9586027e56a809f802a027e572809f955a027e573809f8022027e27f809f8eb6027e048809f810e027e56d809f87722b2a043cad5010f2b3c043c2f3010f1d24043c721010f1c8c043c1ef010f1324043c0cb010f2b2c043c88b010f1644043c0bb010f058c043c7f5010f0edc043cac9010f08c4043c39b010f14fc043c531010f063c043c185010f0b24043c65f010f09f4043c88f15b90046008808782ca163a037c2e300df14fc253406b819601ae35b806b8d5201ae1e3806b8dd22342008c01700232b0c008cad500232b3c008cae500230054008c4b900231004008cabf00232ab4008cae700232b2c008c0bb0023058c008c06300231fd4008c1370023124c008c899002307bc008c06b0023111c008c2b500232b4c008cad1002329e4008ca5700232964008c08700230664008cac900230044037c48300df139c037c5e500df044c037c10d00df1bcc037c05b00df0134037c37700df2b6c037c0cb00df0644037c6b700df1aa4037c06d00df2274037c3c700df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e2d781c38e1a070e0e1824d80b60936373824d8fc209361dd824d876e0936275824d82220936138824d81ce0936002824d849a0ae600c82b9907a0b52126c79b049b079c126cad3049b280c126ca01049b2944126c789049b17bc126c667049b093415cc273057306b4396411b8f36046e501811b9586046e0fe811b8afe046e241811a85132b2c144c31d05131d84144c01105131acc144c2c5051308ac144c68b05132004144c80705130a2415cc435057310c415cc43305732b4415ccae705732b6c15cc5af0573224c15cc5690573016c15cc3b705732b2415cc2c905730b5415cc08b0573022415cc86d0e81098e0088263816a098e56f82638d0a098e56582639586098e18e82638ec2098e35982639406098e50082638802098e2cc82638bba098e3bd826395a2098e0c4826395b6098e1448263897a098e11b826383fa098e1c48263911a098e21982638852098e2b4826384c60ae62d782b98e1a0ae656482b980b60ae641982b986320ae63f082b982220ae624782b98e420ae644882b98df60ae621d87fa85132b44144c76105131acc144ca0105130b14144c22b05131a2c144c311051310d4144c433051310a4144c8330e19070e3cd81c38f42070e50081c383860a26349870884c72b44131c0b904c703d4131cac904c7097c131c5910db108de24182378ef208de3b78237862a19f2115c68b03f907fe57281ff886623920efcad303bf20040efc76f0be9075e24681d7868e0e7a0e1cad30387224c0e1c88d03872b9c0e1c483038715ac0e1c6ad09b9067e318819f8b36067e6d6819f864a067e2c686be833739ec48940cd858203366cf80cd8d2e03320ccce931225065e7cb80b2831b1d7c0c6c8130635004e6ea80139a86004e56980138252004e31580138052004e1b2801386c6004e2e780139b46004e31c80138c8e004e160801395b6004e15680139a36004e69d801386e2004e6cf80138c6a004e321801391b2004e3e680139cbe004e494801389be004e48680139b36004e31880138c82004e48180139caa004e73680139d16004e00f80138c7a004e00580138d2e004e173801390aa004e009818d8e4e34b208ec903023b34144a140bd817a04720acc605012d02f605e815987ba051208ec87f023b04740acc0ad0299051e3cc81478f6a1c3208fcae7023f1ddc08fc779033d01de03b8ae4820b0c6c082c7bb0b3103be36a8ad080ef059403bc0ef00ef004403bcacb00ef1ff403bcadf00ef041403bc6b300ef01dc08fc9b5023f1da408fcac1023f13cc08fc05b023f16bc08fc2eb023f044c08fc11f028f1a140a2411f936a047e3b4811f81161d02082c077020b03bc082c9b5020b1da4082c011020b2b2c082c619020b1ff4082cac9020b0654082c6c3020b2b6c082cadf020b2504082c7df020b041408fc685028904161f0826280ef03bc03bc76900ef004403bc10500ef1acc03bcacb00ef0ee403bc7fd00ef2b6c03bc15900ef231403bc98700ef2b2403bc18d00ed04160088105820a047e565811f8772047e1de811f95be047e462811f8d66047e56d811f936a047e3b4811f9582047e008811f828e047e564811f8676047e11586a2820b03bc082c9b5020b1da4082cad3020b2b7c082cacb020b0edc082c3b9020b0ec4082c7fd020b24f4082cadb020b22bc082c8c5020b1ebc082c14d020b21cc082c795020b022c082cadd020b0ecc082c263020b1d04082c6f7020b0444082c3d9020b0644082c83b020b09c4082c041006503be0b280ef802203be20080ef81de0416359810595960416307810591e6041630f810583c22b6a077c40101df1da4077c01101df03bc082c6b3020b2b2c082c3b9020b18a4082cadb020b0564082c8c5020b2b24082c18d020b02e403b40ef802203be35980ef802203be08280ef95be03be56080ef936a03be21980ef880203be27f80ef890603be34580ef832e03be3b480ef887203be56d80ef816a03be34280ef812203be1dd80ef940203be077811f828e047e564811f9282047e115811f8fbe047e1f6811f8b32047e3c1811f817e047e08f814c832f280c0cbc76f032f1de40cbcad1032f15fc33e41479596051e0c681478172051e0a68147828a051e05188c881df051c077c10501df1da4077cac101df0c6c077c68b01df2234077c10501df1da4077cac101df0e94077cad101df0044077c31b01df1a2c077c2c501df106c077c43901df2b6c077c19701df0564077c6b301df2b2c077cac901df03bc0ccc3b703330ec40ccc18d033302e40ccc6e7033323140ccc2d504e1065e56081978ed2065e0828197874a065e56881978836065e573819788662392082c011020b1acc08241478ed2051e4da81478e82051e04581479596051e0b181478772051e1d88147927a051e56f814795b6051e4628147828e065e0a681978a02065e05c819787ae060e4a08ac8820b1da4082c9b5020b1d04082c08b020b1d24082c669020b04140c1cacb03072b7c0c1c19903072b040c1c769030726d40c1c011030728040c1c1970307060c56d41978466065e4c38196833310cc0c341838802060a082c31d020b2b4c082c9b5020b10e4082cadb020b2b2c082c3b7020b0ec4082c93d020b2b7c082c14d020b22bc082c0ad020b02e4082c87f020b041456441978d5a0e8a0c3c4010eb5) (ReplayFast.packedGroup 6 0x6240e0c435038310cc0e0c5af03831c340e0c5c3038306340e0c61f0383123c0d541898802062656581898022062618e818994020626307818983fa062649e8189890606260a6818981ee062604581899356168a066c0ef019b02fc066cadf019b1a14066c1c3019b0044066cacb019b0c74066c761019b03340c4c435031310c40c4c433031316bc0c4c18d031106ae1d881ab824606ae23487488313016c0c4418d95b606363b0818d802206362d7818d8b220636564818d811621e20c4c4f3031324f40a640cd95be033634280cd81de033605f80cd851203366ea80cd9052033670580cd8386033600880cd816a03366c880cd9596033663180cd8312033640780cd831a03360c380cd8116033657380cd992e033609480cd8c5603364a480cd8b1a033601f80cd9a0a033600f80cd802203367cb80cd9406033650080cd95be033603b80cd877203361db80cd9e3203360fe80cd95b6033672f80cd81d2033649a80cd899a033601480cd9b5603366a180cd8b46033649480cd8c7a03362e780cd937e033653a80cd825a033668e80cd801603366d180cd95ba033674980cd9f56033669d80cd8c7203361a080cd816603361b880cd8c8e033673c80cc831b061c0c6c1c3031b2b7c0c6c685031b03bc0c6c0bf031b2b2c0c6c31d031b24f40a6418995be0626342818981de062605f8189838606260088189959606265618189863a0626501818988020626568818989ee06260c4818d83fa06361dd818d95b60636266818d95ce06360c681ab811606ae2d181ab87c606ae4df81ab896a06ae56e81ab8e6206ae04481ab904606b20c6c401031b13dc0c6c93d029903be0e180ef802203be05a80ef959603be56f80ef958603be18e80ef8ec203be35980ef940603be50080ef880203be03b80ef8b3203be077818d897a06360f0818d90fa063656d818d8aba0636568818d855206362f9818d8ee60636573818d8aee06360d6818d89ae06360c681ab886606ae11981ab90e206ae3df87e2831b183c0c6c3cf031b0e6456e40ef802203be05a80ef8d6603be2cc80ef8ec203be077818d831a06ae21a81ab8866051a0c6c401031b06340d5c18915b50636008818d816a0636077818d8be606363b0818d8d660636500818d831a06ae04581ab8b4606ae12d81ab937e06ae49881ab95ba06ae2c88218831b20a40c6ce0b031b098c0c6cdd5031b00440c6c0b5031b1acc0c6c599031b03bc0c6c7bb031b36ac0c6cd91031b2b7c0c6c685031b325c0c6c1c3031b04a40c6c62b031b25240c6c58d031b00fc0c6cd05031b318c0c6c7b7031b31240c6c029031b24a40c6cd1d031b34ec0c6c8cd031b368c0c6c639031b191c0c6c2c1031b007c0c6c63d031b002c0c6c401031b01dc0c6cacb031b1d840c6c189031b397c0c6c697031b061c0c6c93d031b0edc0c6c091031b3c640c6ca03031b1dcc0c6c843031b203c0c6c20b031b0c740c6cf97031b28040c6cd43031b0dc40c6cd9f031b18d40c6c14d015b02b40c6c0b9031b14040c6c61b031b2b240c6cfab031b0f240c6c941031b02cc0c6ce93126d03be00880ef816a03be35980ef8b3203be0e180ef863a03be3b080ef940203be20080ef95a203be0c480ef95b603be077818d886a0636219818d88520636119818d8b5e0636419818d8c3e063627587b081df1004077c01101df2b44077c18901df2b6c077c0b501df1acc077c59901df280c077cadf01df2b0c077c4f701df07f4077c3bb01df1334077cae701df03bc0c6c08b031b168c0c6c3e3031b26fc0c6c4b5031b2b740c6c731031b02240c6c1ad031b05c426a40ef802203be56f80ef958603be41480ef95a203be56580ef83fa03be26680ef95ce03be0c680ef904203be04e80ef880203be78c80ef890603be0e180ef89ee03be49e80ef876e03be34280ef992e03be09480ef8c5603be4a480ef98c603be44480ef805203be15680ef81e203be03b80ef831203be72f80ef95b603be70580ef816a03be6c880ef803e03be13180ef9baa03be6d680ef8c7a03be00580ef858a03be35980ef8b3203be10580ef81de06ae34881ab8cf606ae18e81ab8ec206ae7cb81ab940206ae7b681ab9a8606ae2e781ab9b4606ae31c81ab8c8e06ae16081ab8d2e06ae12681ab834606ae49481ab9a3a06ae69d81ab86e206ae6cf81ab8c6a06ae32181ab91b206ae15c81ab815a06ae05c81ab81ea06ae28081ab8c3606ae56481ab84ca06ae10381ab9f5606ae1e481ab928206ae2c881ab8d3a06ae74981ab866a06ae23281ab8d0206ae7b181ab8aea06ae3c581ab87a606ae0e081ab835615ba15cc401057313dc15cc93d02990936573824d95b60936008824d84160936359824d94020936119824d82f609360a6824d8172093607a824d95920936132824d8dca0936180824d8dc609363f7824d87820936526824d8f862baa0e1cadf03871a140e1c761038700440e1ca01038710040e1cacb03872b4c0e1c263038702fc0e1c79b03870a240e1c1e7038707840e1cadb0387070c126c1a9049b10cc126c1fd049b046c126c483090d070e20081c39596070e00881c395be070e56181c395a6070e05f81c38512070e25e81c383c2070e56d81c3863a070e08c81c38f36070e0f381c38ec2070e35981c39402070e56881c38236070e21a81c38866)) (q (ReplayFast.packedGroup 6 0x186123806186ae1f5a009c01100271acc009cadf00272b0c009c0cd00270594009c1f500272804009c40100272b2c009c01300c310d4030c43100c310cc030c70500c32b6c030c59100c32b24030c061015b2004056c80f015b051c056c5c3015b2b4c056c009015b26ac056c78d015b02b4069c59901a7034c06cc1d701b313ac34940d38b92034e2998a7a815b02e4053c18504b10186565806180260186218806195b60186066806183ea018600880618d6601862198061886a018638280618b22018656480618172018602d8061831a018624680618852018656f8061958601861a3806182ca01865688061814e0186279806195a6018649e806180c20532009c0ef0027203c009cae700270044009c0ad00271e6c009c0bf00272b2c009c6b300270334009c165002707d4009c0770027004c069c08b01a72074069c25b01a70f8c069c9bf01a72b74069c08901a72b24069c01101a72804069c3c701a707d4069c1fd01a7217c069c48301a71334069c70101a71d1c069c1cd01a70444069c0dd01a7038c069c93911d9004e41480139c16004e56f80138d0a004e348801381de004e40780139016004e4068013815a004e56580138456004e5618013819a004e0b2801380ee004e0c380138b1a004e56980138252004e3158013992e004e4a480139a0a004e57380138022004e3d380139b22004e3cd8013817e004e0fa80139f2e004e50180139402004e63180138772004e1db80138762004e78c801383fa004e0748013926a004e09180138906004e26680138052004e7d580139b56004e49480138166004e68e80138026034e68980d3838a034e0e680d383d6034e0f880d38222034e06980d98da203660a880d98e8e036606c85a081df02b4077c0bf01df2b2c077c22b01df2b7c077cac301df0334077c16501df1004077cad101df13dc077c1fd01df0eec077c3b901df120c077c4cd01df2b6c077c06101df03bc082cae7020b02fc082c011020b1acc082c1f5020b280c082c08b020b2074082c9bf020b29a4082cadd020b0224082cac9020b17b4082c591020b06b4082c1dd020b15ec082c731020b0734082c561020b102c082c111020b036c23e40ef959603be0b280ef95a603be49e814c815b03bc056c011015b2b2c056c6b3015b2b7c056cac3015b0334056c1f5015b2804056c401015b02d4056c829015b1664056c5f3015b0414056cdab015b02b40c4c08b031320740c4c25b031326fc0c4c7ef03132b740c4c08903132b240c4c18703130ee40c4c2f503130bc456d40ad905202b670580ad802202b611580ad816a02b66c880ad8b1a02b656980ad825202b631580ad95be02b634280ad992e02b64a480ad9a0a02b663180ad8f6e02b662480ad805202b649480ad9a3a02b650180ad8ee602b642180ad8f6a02b610580ad8d2202b606680ad9f2e02b650080ad830e02b66ea80ad8b1a02b656980ad825202b631580ad992e02b64a480ad807e02b669d80ad919a02b66d180ad8c7202b632380ad858202b600f80ad8c7a02b600580ad9a8602b61b880ad9b3e02b631a80ad8c8602b646c80ad9cb202b631f80ad901602b640780ad901a02b600880ad8d6602b656f80ad958602b60b280ad83ea02b656580ad80ee02b61dc80ad876e02b61d880ad9e3202b656d80ad9cbe02b611980ad838a02b60e680ad83d602b60f880ad815a034e1dc80d39cbe034e56d80d39e32034e1d880d3876e034e6ea80d38b1a034e56980d38252034e31580d3992e034e4a480d3807e034e69d80d3919a034e6d180d38c72034e32380d38582034e00f80d38c7a034e00580d39a86034e1b880d39b3e034e31a80d38c86034e46c80d39cb2034e31f80d3828a034e09180d38222034e7d580d38166034e0c480d390b6034e02080d381a606661fe819989d206661e4819883130ee40c4ce5f03132b6c0c4cf19031337540c4c58d03132b4c0c4c129031318ac0c4cc97031325240c4c03f031334ec0c4c8cd0313368c0c4c6390313191c0c4c2c10313007c0c4c63d0313002c0c4c3710313367c0c4c6350313190c0c4c8d9031339640c4c63f031300440c4c6b303132b740c4ce91031326fc0c4c913031306ac0c4c3cb0313161c49840ef959603be11580ef819a03be20080ef95a203be27b80ef89f603be0fe80ef890603be26680ef95ce03be40a80ef959603be1dc80ef95b603be56f80ef877603be56980ef802203be35980ef95a203be2a880ef83ea03be56180ef8d0a03be34880ef816a03be2cc80ef81de06260458189903a06263a5818984b606264df818982fa062656e818986be0626374818981120626564818989aa06262c8884c81df2b9c077c81301df2054077cad301df2b2c077c93d01df0edc077c3b901df2b44077cadf01df2b0c077c34701df0594077c1f501df0934077c1bd01df0994077c0d701df03d4077c6df01df186c077c14501df0f5c077cadd01df0e64077ca8d0975029e50080a78d16029e40380a7911a029e2a680a7873e029e1db80a78762029e05380ef8dbe03be13880ef885603be37380ef90661c1a066cacb019b2b7c066cac3019b0c74066c761019b0044066c6b3019b2804066c401019b1a14066c1c3019b03bc066c0bf019b1e6c066c0cd031312f40c4c1e1031321f40c4cadb031315740c4cad10313) (ReplayFast.packedGroup 6 0x217c00bc931002f0a6c00bc771002f107400bc55b002f12dc00b403982ca00e60168039900200e65698039802200e65658039802600e6030803995be00e656180398d6600e63b080398072019601d806589e6019602d8065839a01962d780658e1e019621a8065844e01963da80658da201963f780658e6e0196369875a80772b2c01dc06100772b7c01dc93d00771a140a640398ec200e6008803980ca00e601c803b886a00ee218803b886600ee56d803b8c3e16ba01cc065007300b401cc80f00732b9c01cc80100732b4c01ccacb0073004c01cc06100732b7c01ccac3007301dc01cc4f30073043401cc0390077003c01dc1450077053401dc15b0077048401dc0830077128401dc4a7007700ec251408387c6020e2948a7680cb00b4032c80100cb2b4c032cacb00cb004c032c06100cb24f4032c14d00731a1456f402d802200b6565802d802600b6030802d95be00b6568802d8d6600b63b0802d863a00b6069802d811600b60168039903a00e601c806587c601964d58065937e01963a5806595ba01960d8806596160196041806581120196564806590be01960ee8065839a01960f58065832a01962b0806589e6019608880658b52019633d80658d22019656d8065876e019606d8065800201963e8806586b6019604080658ae2019609c80658ab21e8a016c0d3005b2b2c016c31d005b1d84016cad1005b0044016c013005b0184016c0bb005b2b4c016c0d9005b13cc016c05b005b0374016cacb005b2b44016cadf005b2b0c016c31d005b0044016c013005b0184016c0d3005b02ec016cad3005b0364016c10d005b037c016c0db005b13cc016c02d00cb016c032c08b00cb1d84032c6b300cb0b14032c07700cb168c032c74b00cb0f8c032c9bf00cb0774032c12d00cb129c032cadd00cb0194056c4f5015b0dac056c47d015b24e4056c083015b2b6c056cac9015b02b4071c1d301c72b9c071c15901c711fc071c1ad01c70674071c415051d036656f80d98ec2036600880d99596036618e80d98d0a036604580d98d66036600980d980c203661dd80d9877203661db80d995b603662d180d98e96036612d80d987c603664df80d995ba036604480d98902036656480d98e6e036642f80d982fa03660ee80d98dd203663f780d98866036638880d9896a036612781608177034c05dcacb01772b7c05dcac301770c7405dc7610177004405dc6b301772b4405dc0130177018405dc07701771a2c05dc80701772b9c05dc0bb01b313cc06cc10d01b3016c06cc0db01b3037c06cc0d901bb10d406ec4330b5d036628180d981b2037656e80dd87f2037635380dd8fca219a06cc939079d02ee40280bb81a602ee04580bb959602ee56f80bb958602ee18e80bb8ec202ee00880bb8d6602ee00980bb80c202ee1dd80bb877202ee56d80bb817603663a080d98e96036656e80d987c603664dd80d987da036604480d992ea036656480d98d2203660c680d990be036605480d98866036625a871681a70364069cacb01a72b7c069cac301a70c74069c76101a70044069c43301a710d4069c5af01a710c4069cadb01a7187c069c4eb01a71acc069c2c501a7004c069c06101a70374069cad301a71a1406940dd8022037656580dd8026037616280dd8d66037606c80dd95be037618e80dd8ec2037621980dd886a03762d780dd8862037656d80dd8c3e037627580dd80c2037602d80dd812603761db80dd819a037640380dd8d0a0b5206ccacb01b32b7c06ccac301b30c7406ccad101b3004c06cc06101b3036406ecad301bb0374071c10d01c7035c071c6850289037656580dd95be037618e80dd927a037634280dd80c2053206ccacb01b30c7406cc01101b31acc06ccad101b30b1406cc01301b3018406cc68b01b3036406ec07101bb033403c40d9900e036634580d9858a036656f80d98d0a0b5206bc0e501af035c06cc43b01b3216c43240d3828a034e00880d3876e034e1d880d3819a034e09180d387ae2192066cad1019b1b7c066c271019b149c066c3d10e6d02ee35380bb937e1fb2056cac9015b17b4056c7b3015b05c42b940618022018605f8061817611c2009cacb00272b7c009cac300270044009c40100270334009c1f500270594009c6b30027004c030c4bd00c307bc030c1e100c31a14030cadb00c30184056c435015b0634056c705015b15a4056c05b015b187c056cac9015b0edc056c0b9015b0534056c145015b028c1d64061802201863598061819a018656f8061958601860098061897a01860f7806183ea01862008061959601860f0806195b6018611980618d0a01860b2806194020186307806183fa018604880618906018603080ad95a202b61ca80ad8dba02b61e380ad86ae02b60ef80ad903a02b60d580ad817a02b605c818280c32b2c030cadf00c32b0c030c01300c30044030c1fd00c3120c030c40100c3183c030c3bb00c30784030cadb00c30334030c68500c30594030c57f00c30184056c0bf015b046c056c1050b950186565806180220186200806195be018656180618026018625e80618c1e01861db8061812201860fe80618d660186066806183de01860fa806183c2018656d80618466018605a8061868e0186500806184c601862cc806195a60186105806182f6018610b80618b9201862c280618d5a))) (q (q (ReplayFast.packedGroup 6 0x2261d8863280972b4c025c04b0113059c044c5d7011105863738270829f2b4c0a7c64b029f1a3c0a7415b88b6153a0acc3db04e1054e101823882a32b6c0a8ce5f02a3215c3b540398c5600e64a4803986c600e669c803986e200e668280399a3600e669a8039921a00e66d080398c6a00e631b80399b5600e66ce8039864a00e64448038829f374c0a7c62b029f25240a7c363029f01ac0a7cd39029f0dc40a7cda5029f34140a7cd1b029f34d40a7c90d029f36840a7c63b029f191c0a7c2c1029f17440a7c64f029f002c0a7cd9b029f18dc0a7c643029f23640a7ce59029f18fc0a7c0db029f2b440a7cdad029f22240a7c337029f00a40a9413f84e204fe05b813e82971e440a5c3a702971ea40a5c1e9076904fe1028240820b10bc05940dd81ba041209cc64518f504b6113812d8e8204b63a5812d84b604b610985fa82532c041cd4121854e04862c387b88237092c11a41178162045e1388117840a08d2089c191022702fc32641079592041e06084c081b32b4406cc6cf01b1025e2ff8096820b07640c940ef937e03be2df874481c72b4c071c5d701c709cc071ca590ee9037e473802881bb1c8c19840db9cb223fa06cc52b15a102565698095851e02562a9809481af1acc06bcacf103d034e56780d38d7a17da066c401022502ee4da87c6815b2b9c056c1e5015b0834056c20f015b2adc43b40a38ede028e56880a3855e0c5a046cae5011b0ec434f40898ef2178a041cae7010702cc041c935124101de219859280df069c189406580b613ca030c205063d011e05a87b28077100401dc7030e3500e648484e2804b045403740179a6a005e4948d1c8027171c0a7400180022b92007ca4d001f26a419540019596000656f8001958600060088001802600060308001802e00060b2800180720006012800183ea000618d800183de000635980018002003e045800f903a003e4df800f80ca0772000c01100031acc000c1ef00032b2c000cadf00031a44000c685000319ec000c1f500030184000cac300030514000c14d0003028c000c001001f01f4007ca77001f2a0c007c117001f0f7c007cac9001f0eb4007c617001f016c007c06715b500060088001959600060308001829a00060f9800183da0006359800183de00060fa80018f8a00063b8800195a600060908001807600060ad800189e60006086800180b6000600780018e1e00063ae800195d2000636d80018dba000600080478fde011e575804788da011e09f87d6804b00e4012cadf004b2b0c012c011004b2b2c012c017004b0594012c013004b0184012c077004b011c012c08b004b1acc012c761004b12f4012c5a3004b096c012c3e3004b26fc012c9bb004b233c012cadd004b1dc4012c089004b0094041cac901072b6c041c85f1261011e01c804795be011e56180478022011e5658047802e011e0b280478026011e03080478d66011e3b08047897a011e34280478aba011e0a28047829a011e023808395a6020e49e808389e6020e02d808381060236219808d8806023609b808c810716bc041c70f010710d4041c48f0107044c3ad40478146011e25e80478022011e359804782ca011e03080478f8a011e3b780478502011e03e804783ce011e53b80478da6011e1f0804787be011e56e8047875a011e02d80478766011e2fc804790621eb201ccadf00732b0c01cc01100732b2c01cc0170073059401cc0130073018401cc039008f022c023c047010707d4041c31b010707bc041c6b3010711b4041c1dd010726fc032c85f0ff1011e01c80479596011e568804795be011e56180478022011e00b804782ca011e009804780c2011e03b80478d66011e3b08047897a011e43e804795a6011e2ae80478d9e011e353804795ba011e04480478fbe011e0a580479592011e1f18047891e011e42f8047804a011e388804792ea2b6a01ccacb00732b4401ccadf00732b0c01cc0110073005c01cc1650073004c01cc061007300e4023c1f5008f0d1c023c31b008f1a14023c1ef008f1acc023c145008f0534023c0d7008f028c023c7cb008f0434023c111008f01c4023cadb008f0edc023c93d008f016c023c233008f09c4023c0cd008f2b4c023c705008f011c032c48300cb1334032c22700cb2604032c26500cb1374032c6a300cb094c1804039959600e6568803995be00e65618039802e00e60b28039802600e603080398ec200e625e80398d0a00e62ae8039828a00e636780398d4e00e62c58a7c805b0ee4083401782ca005e01c80178116005e01680179002005e56980178022005e56580178026005e030801795be005e35980178ec2005e00b8065903a01964d58065937e01964dd806595ba0196585806581120196564806590be01960ee8065839a01960ca806589e6019656d8065926201963b880658d0a1d3a00bc761002f004400bc6b3002f00e400bc08b002f00b400bc077002f168c00bc25b002f0f8c00bc9bf002f26ec00bcadd002f0f1c00bc025002f2b6c00bc233002f10cc00bc011002f1acc00bc761002f00e400bc08b002f004c00bcacb002f018400bc02d002f096c00bc5a3002f26ec00bc3c7002f0f8c00bc077002f26fc00bcadd002f009400bcadb002f08cc00bc089002f2b2400bc80f002f2b9c00bc12d002f129c00bc467002f11bc00bc345002f) (ReplayFast.packedGroup 6 0x28040a6ca03029b009c0a6c14d046f1acc11bc1ef046f1f5c11bc599046f08cc11bc871046f1dcc11bc7bf046f1ed411bc26d046f059411bc2e1046f082c11bcadf04472b9c111caad0fed07f60f08aca81a70004069c1f501a70594394407d800201f603e80d382ca226203ecae700fb01f4069caad15bd01f656f807d82ca01f6573807d800201f656a807d802201f6572807d940201f6501807d8c4201f6394807d85c201f6569807d888e01f6367807d80fa034e2c280d3846e034e13480d38ad6034e19180d38e32034a0eec1fd1595034e0fa80d38022034e14180d38446034e35980d383de1c3203ec00100fb2b5403ec01100fb0b8403ec6cf00fb111c03ec72900fb07d403ec62100fb2b4c03ecae700fb280403ec40100fb009c03ec40700fb0e2403ecadb00fb07bc03ec6b300fb067403ec7d700fb1a8c03ec71f00fb1c5403ec72100fb17c403ec2bf00fb0c8c03ec91f0b61009e000802795aa009e03e802781a6009e00880279376009e4d580278d66009e00a802782ca009e01381dd8e36077613f81dd8b32077650181dd94d2077656581dd95be07760f081dd95b607760ee82d383ea0b4e0f782d384660b4e19182e083bb2b540eec01103bb21f40eec2e303bb2b4c0eec44703bb082c0eec77903bb1e240eec85d15cd034e57280d38002034e03e80d383ba034e56a80d39596034e0b180d381a622620eecad503bb2b2c0eec1630c41034e00080d395aa034e00880d39596034e0b180d39376034e4d580d3802a034e4df80d395ba034e06981dd83de07760fa81dd8d66077605f81dd85a6077656f81dd803207760ee82d5888e07120eecad303bb29440eec00103bb2b540eec01103bb2b2c0eec16303bb02fc0eec5ef03bb1e240eec22903bb06b40eeca0303bb180c0eec60503bb29f449f40d38002034e56a80d39596034e0b1872880fb000403ecad500fb01f4069c163159501f6069807d800201f603e8ad481a70004069cad501a7034c0eec1ef03bb059439440d395ca034e16a80d383ba034e06982df84fe0b7e56582df80020b7e56a82df95a20b7e00882df82c60b7e0f082df8e520b7e56d82df83ea0b7e4d581a885ab000416acad505ab2b4416ac01105ab02fc16acacb05ab058c16ac72905ab07d416ac1ef05ab26fc16ac6b305ab26ec16ac9ab05ab2b74169c5f905a706a4169c85f11ad0b1628882c588b6059a15fcae7057f246c11442bd959e0af62a582bd96020bba15dcad505770aa417142b9867a0ae63478d34854f02c443541278402049a14dcad305371dbc14dc81908310a5e68e82978b1a24a2144c5270e650a063bc873284cb1d04132c21b0821098e0fa82638ec20b7212cc84715a1095e0fa814a833b1aa414b412f825e0676494819d89c60676192819d8b060672127cad3049f2944127c2fb049f1cec3ba424d8d9e0b82125c24b038b0714172424b8d9e2a0a0e2c1c505c109063498598826b1dec09a41c585a60712115c74b0457096c2fd4219876208662658502818f0bdc063c3db018d04b6382812d825a1c3a037c06f15a1084e38282138e1e084e113859e805b1c6c016c0bf005907f61dc81fc84170abc105c2a90171011e02385988173000405cc0b904170594394414d82ca1ca205cc01101732b4405cc00101732b5405ccad3017307d405cc1ef017302e40a6c9ab029b26ec0a6c1a9029b0f1c0a6cadb029b2b2c0a6c163029b082c17e40b9800202e656a80b983de02e60fa80b9802202e656880b9843202e656980b9903a02e63eb80b98e4202e605c814d88020536454814d95b605360f08aca817307d405cc00101732b5405cc21901732b4c05cc29701731d0405cc1ef0173004405ccad101732b9405cc76f01731ecc05cc0bf017319ac05ccacb0173058c05cc2130173051405cc14d01730e8405cc0b904572b24115c56304570afc115c6050457032c115c27304572b6c115c2fd04571f2c115c483118d02e605c825684331acc008421783d2085e1088880831307940c4c20d1101024e72a8188806f00dc049c093042f17640884213900219e2105c4830d95081e5698207903215aa0fec30915b5012e2f5804a83e319cc57241c3836e070a0f5c5c914f9045e08b8ace80970724025419993ca066209fc13f159d02f605e8acc83bf13e4572405187aa0142032c16500c901c6039807083bb1acc00841d9802a123a0e1c1cb0385075e57281d78772183a01fc58d007d074e42981d390ae206a0e6c165039b0eec27941c582ca071617081c58002071656681c589662b7a0e1c6070387064c56641c1888e070615484aa802f18d400bc637002f36b400bcd9b002f163400bc017121900b60168aca81732b2c05cc0b9005906f615681bd8ca6067a020c041021506c64dd86c883571fbc0d5c2bb050506761b0819d854606763258dd4823b397c08ec01f023b18f408ec00b023b0d8c08ec06b023b368c08ec639023b191c08ec2c1023b1a5c08ecd39023b0dc408ecd9f023b18d408ec643023b236408ec0db023b0b9c08ec283023b220408ec11d02a104e609c8c7c8333135c0ccc9e30ab1065656e8195935a16220c9cc7d03271f2463d418d9cae0636727818d9ce21522061c2f70187030c1cb41899cde062673681898256393a0c1ca5f083105c61ea830c82cf0f54296408995ca)) (q (ReplayFast.packedGroup 6 0xde5738037892600de5698037828600de56d8037957e00de0a980378e5200de4da8037959600de36980378eca00de40f803785f600de40e803785a600de0f78037893200de564803795ba00de065803782ce00de0608037818e00de445803682872b940a1c06d02872b240a1c19902870c5c0a1c6b50287050c3a640f7840603de4da80f795be03de55f80f7950603de52880f795a603de10080f680db01b456540f795be03de4da80f7957e03de54180f794a203de56980f795ca03de36980f7825e03de3b280f7867603de56480f781ee0d06169834195ba0d06565834181820d06063834182320d061628270867726d417d40f7936a03de56f80f7957e03de0e280f7888e03de0a980f78e5203de57280f78da603de14280f7890603de54180f790b203de08f80f78d6e03da143c1991591050e3f8820a823f04bc08fcadf023f2afc08fc143023f100408fca6b023f054c08fc6c7023f092c08fca03023f280408fc287023f00ec08fc78f023f0a1408fc11f15a5092e565824b957e092e0a1824b8802092e4da824b8eca092e567824b838a092e18c824b850a092e121824b8736092e060824b85f62b220a1c9b50495047e08f8142825f2b7c097c82b025f1724097cabf025f054c0034129880204a63cf80cd806203361018128817b033405ec12f01790a5e0668296837b03340de41d383a602f209cc139017906c60d880bc802f033400b41c1838202f20adc15b0179025e04b80bc81df03bc05e404b809602f201cc0cd0071038e07180bc829f03340a7c14f0179064e0c980bc833f03340cf4331819a24a2156c0cd05590cae066894882af03340ab4329914202f2000c00110a10c9e00085a6864712ac05e4287850e02f2099c13301790c7e39280bc863b227c05e4131826202f218dc4f101790c6614380bc862f0f0c05e4315881202f2189c8a3017901a603480bc8623192c05e418b831602f216bc2d701790c362f380bc86131f7405e40f3819a03ca183c0cd06f90c0e066836c85ff03341a742a3819a0a8a17ec0cd064d0bee2f380bc85ef175c05e42f3850e02f2178c3ab01790bae25980bc85cb000426d42df898a02f216ac49701790b4e26180bc857f10fc05e4289884202f2134c417017909762d980bc846f16b405e421f860602f2105c0010cd907f634180bc83bf16fc05e41998b6e02f20b7c603017905ae33b80bc82a71a1405e40ff8cca02f207ec5eb017903ee2ff80bc81f317f405e40f58cba02f2076c6610179023632d80bc80fb192405e4079917a1f3a018c153159d008605e802182ca232a00cc0bd0033133400cc2af003310a400ccaad00332b0c00ccabf0033147c00cc08d003313fc00cc07900330f9400cc401003312b400cc0ff003303b400cc0fb00332b3c00cc0fd00330064010c4a700430b74010c477004311e4010c16b0043057c010c0f90043040c010c25d0043008407a4019817a006607e8019899a0066157801983ea006635980198986006600c803194f200c62f38031903a00c62e48031959200c6018807d8a2601f61cf807d80fa05be248816f84c205be052893281fb02fc07ec2af01fb03f40b7c101038903f626680fd885203f628180fd880203f625b80fd959e03f6359871a81eb100407ac4b701eb0a24567407d885201f6568807d81fa01f6573807d80fa03d607a81de81fb2b9c07ec42901fb2b4407ec0fd03bd01f6573807d885201f6568807d899a01f603e816f880213fa03ecad100fb2b9c03ec4cd00fb0abc03ec01900fb10a403ec16500fb2b7c03ec0bd00fb1e1403ec2dd00fb13fc03ec3e500fb07d403ecacf00fb179c03ec6b300fb21ec03e40218bfa008603e8021804200ca045c0bd0117022c0b7c5bf02dd06064218ade82c70ca40b1c68f09c50566296815982ce05620a6c2ff15b5051605e8145839e05160ed843e82472ab456f40d38bee2b3a066c001192902f60008acc8173190405cc4e3017318c405cc3251b3902a60cc875880fb03fc492407b843e02a201ec07b007900ee15281c4804f120c27f4011817e0432007c1f5001f1acc007c1ef0465000656f80018002003e56a800f9596003e0b1800f801e0046556801195ce004610581c4801f003c008c027002301f4008c011007700ec541407d801e01f6013807d800201f6003807d8b9229fa008c00f0023009c008ca8300230004008cacb00232b54008c16300230b84008c5c900231b3c008c859002301f4008cad100230004008cacb00232b54008c16300231ca4008c1f50023004405cc1ef0173060405cc1e101732b7405ccadb017320c4438403b80fa00ee000803b801e00ee565803b8b9200ee003803b95aa00ee0b1803b8e5200ee013803b819a00ea03ec6b3002100ee0fa803b959600ee0b1803b903a00ee3a0803b807601f63fe807d8cd60512007c011001f003c03ec0b50299003e0fe800f81a6003e000800f95aa003e03e800f8172003e568800f8022003e200800f804e003e05f800f8f42003e565800f82c6003e0f0800f8e52003e170800f8232003e56d800f88da003e105800f9152003e045800f8cd6003e573800f817a003e091800f95be003e0078adc83fb00040fecad503fb07bc0fec1650e510536200814d829a07f656d81fc829b00440a6c07d029b2b440a6c0d3029b00040a6cad5029b) (q (ReplayFast.packedGroup 6 0x9fc069c0d3044b3c6414640d3959e034e56580d395ca034e37880d38dda034e4c080d381a6089607c822595920896112829185a62b72146c6d1051b1fbc146c58d051b0f1c146c28d05231004148ca79052309b43a4428d9f2e0a36556828d9f560a3655f828d81660a36573828d95ca0a36689828d83ae0a363ad828d81220a3627f828d95b60a3672f828d876e0a36266828d82620a366d5828d851a0a460338a78851b2b0c146ce0d051b0ba4146cd3b051b2334146cd91051b368c146c5d1051b1eac146cd35051b0cf4146cd9f051b18ec146c383051b002c146c635051b0e04146c2c1051b1a5c146caad051b2b9c146cacf051b280c146c0e9051b24d4146c029051b0cc4146c2d3051b1d24146c6a3051b3a4c146c26f051b3754146427f82e609fe565827f844e09fe368827f8fde09fe378827f8dda09fe37a827f8df209fe21a827f94ee09fe53d827f880209fe0eb827f80ce2b6a115caad035505ee200817b8da605ee5c58a7882e71bc40b9c6ed02e71bd40b9c6f902e705cc0bdc98102f708540bdcacb02f72b940bdcadb02f707840bdc4b102f72b3c0bdc30f02f703e40bdcac902f708940bdcadd02f7077c096417395ca05ce0b9817b844e05ee37c817b8de205ee376817b8dea05ee21a817b82f608ae048822b89fe08ae266822b95a208ae368822b845609fe178827f83be09fe56e827f8fde084e0b4821395aa084e35182138c46084e35182138e92084e56982138c4e084e28482138aa605620bdc16902f72b540bdc4b102f712b40bdcacf02f7219c0bdc21302f700240bdc17b04ff2b4413fc2af04ff1334037417b82d205ee258817b959e05ee433817b82f609fe09a827f95aa09fe32a827f8f7e09fe3de827f95a609fe21e827f8a1209fe3f785aa82e72b940b9c6ed02e70a440b9c17304ff12c413fc0ff04fd05ce0b4817395aa05ce45281738dda05ce56f8173863205ce17581738f1e05ce0b4817395aa05ce5738173955a05ce3f0817390b205ce0ec817382e604f205bc271016f02dc43442918de20a4637682918dea0a4637c812c827b2b9c09ec581027b2e0c3ab403d959e00f6569803d83ee00f6152803d85de00f6148803d827a00f2111c165007508860f6822185660b72100c4c715a9065656e819583520656359819583be0652070c2df0e99035607080d4836b3c240dacf07036b0fac0dacadf036b2084573418b9b5a062e3e08daa82c7137c0b141838b06060e2248182820f1ad408341779ba605de6a18177910205de5698177862205de0148177866205de347817789c605de19281778b0605de1b0817781e605de2e28177888a05de42b8177850605de0bb841083070cc4416416982a62b7a04ccf190131050e56e814383be050e4df86f681cb03940a1c6df028714d40a1c3b702870f6c20941298d660b4a08fc15315bd03de36e80f78dca03de56880f7910a1092062c1f5094902b62c882d4814f0bdc3ff406d95a601b603e8182806f143c01bc0a704f900b6097802d95be00b655f802d838a00b6223802d82a600b6394802d805a00de5358037880200de08f8037936a00de3b28037850a00de241803780da00de01b80ad93fe02b611080ad815a031606280f7855203de57380f78b0a03de1f980f7844603de4e880f793a603de48f80f78e8203de56880f784ba03de11b80f785be03de29e8612818f2b3c063c239018f0e6c063cb01018f0bec56440c5825e031601680c594d603160e280c5888e03163b280c5936a031656f80c5957e03160a980c58e52031608f80c58802031614280c580da031605680c58832031601b80c58442031607a8740815b2b3c056c129015b0bec564403795be00de55f8037823e00de0168037825e00de5358037838a00de2008037888e00de0a980378e5200de4da8037850a00de01b80ad80da02b656780ad8eca02b605680c588c2031656980c5818a031e10680c783ce031e09480c7912a2b22062cadf018b2afc062c12f018b0714062c447018b054c062c11f018b00b4062c401018b29ac062c037018b1ca4062c285018b01b4062c0ad018b1184062c483018b2b44062c765018b05a4062c3c7018b25bc062c70d018b0644062c0310abd02b655f80ad838a02b622380ad82a602b639480ad850a02b656880ad8eca02b657380ad8b0a02b605680c5938a031656880c593d60e2a036c48300db111c036cad100db2804036c48b00db0e54036c2a900db031443b403795be00de0a9803783de1ca2016c1c5005b2b94016c037005b0c74016cac9005b2b3c016cadf005b26d4016cabf005b2a0c016c6cd005b1acc016c737005b00b4036c71b00db182c036c47500db2b6c036c16f00db142c036cae700db22bc2f4403795ca00de4da803795be00de55f803782a600de39480378eca00de3698037806e01b60c8806d831601b63a0806d8fae01b612e806d833201b6564806d959601b603680c78c52031e56d80c78746031e38280c7915e031e44d80c78366031e2c380c78776031e39880c782d6031e07f80c7836a0b9201bc9b5006f2b7c01bcabf006f2b9401bc6d3006f00dc063c239018f08f4063cacb018f1d94063c0c1018f0b5c564403795be00de55f8037936a00de57280378da600de0e2803782a600de541803790b200de2e48037825e00de3b2803781ee) (ReplayFast.packedGroup 6 0x2b940a0c4b1028305a40a0cad5028300140a0c1e3028307ec0a0c1f902832b2c0a0c2b702832b9c0a0c1410433133410cc21906090ade56782b795ca0ade25882b7850e0ade56982b780fa0ade0b482b795aa0ade0f182b784060ade3c7806c828310a40a0c423028309f40a0cae7028313340a0c2af02810a1e0b4828795aa0a1e0b2803a850b05a4142c7d715a9078e56781e38736078e11c81e3817e078e58081e3850e082a0cbc199046904967d5812480232b7c008c011032f054c56a4011844600460088197959e065e0cb81e382d2078e0ef81e395a6078e11a81e38682078e0b281e3856e0cea0cbcadf032f0c8c0cbcfab032f078c092cabf024b2ab40cb401195ca0046092801183be004656f801183b600460028011836e00461a7801186a20046142801185b20046573801195a600460d68011846a0046565801182ca00460108011873200421a8c1df06a326fc236434f83be0d3e56f834f937e0d3e556834f88da0d3e1428ae685b305a416cc2a505c50a1656f8285855e0082092cadf024b0c8c092cfab024b3e5c092c125050b2ab4142cabf0165049656f8125937e04967cb812595ca04967d58125864604961c38125823e0496092828595ce0a16059828588020a162668285850a008211ac07d041502be02c80af815e18b2092c2d9024b23a4092c12515a5078e37f81e383c608d2008c01106970944257432386460d2e0b48ad486470c8c1a5c07d069705941a5cad306970a940e2432383be0c8e6a1832383960c8e0ed8323836e0c8e0c0832395be0c8e78c832386460d2e567834b9b220d2e0b2834b82a60d2e565834b98c60d2e56a834b9c1a0d2e310834b8e520d2e3c7834b8d8e0d2e2a0834b95a60d2e12b834b95ce0d2e689834b83120d2e52f834b8652053a1a3cad5068f077c1a3c9bf068f11b41a3c2dd068f0abc1a3c8bb0d810d1668981bc8347346c0d1cd1d0347344c0d1c1a306610c8e0ef832386820c8e191820a868305a41a0cad50683080c1a0c1f7068305941a0c2b706832b9c1a0c78f00d90c8e11a832382d20c8e0b28323856e0c8e191833b95ce0cee05f833b82d20cee56a833b8f1e0cee036833b8f3a0cee17b839a86472b54191c2a505c108d656f8235937e08d6000823582ca08d60a98235817e08d656a8235864608d611a833b95a60cee15282e0846b26fc11ac1df046b0b6411ac087046b2ab411ac401046b02d411acae7046b08d419dc2af0677064419dc2630e810c8e5658323800a0c8e101832383ee0c8e0fd832386460cee10f833b95a60cee3f3833b84ce0cee572833b95ce0cee038833b86f209c218bc6b3062f1d8411542f789622b92176c163104d0b960b482e582ca1ca20d3c76f034f069c45942d59b260b5605a8d9085470594151c2a305ab1c1416ac1ef05ab05a416d42a395960a8e14882a38802035a148c11f051b005453c427f95a609fe390827f94ae1d9a0bdc40102f705ec13fc015023d099e5568a7a84571c3c115c0190b5d089e00c870e844b346c69d42158fd2082a0f5c1f503d707bc46f41a7816a1eca0cdc1f503371d8416d405f80be099a095c63f02571a5c095c12b1cad019e270806780b6019e033870e82eb287434a402580720096321802591b200960498025836a0096304802584f6009600d802585460096079802482971acc0a5c2690ba9047e08f814b83d6001a089c849022723ac56840d983ea036608987408103020417640d383be052a03dcadb00f71c4c03dc07b0e2d01be0b2872880d31724034c4470685006656f801980aa006600c806983b20baa00cc6f1003305d400c405582a62b5200ccae5003305cc00cc06700332b4400ccadf0033089c00cc6ed003310d400cc7ef0033006402ac21500ab0e2402ac4cd00ab08ac573401995a20066572801994ee006653c80198f0a006655680198b92006656a801995ce006603c8019899a006627f8019873e006623380198032015602a806987ca01a60d380d880332b4400ccaad00332b9c00cc4cd00332b3c00cc73700332b2c00cc01900dd019e0b98067844e019e36880678fde019e565806781a6019e034806795ca019e37880678dda019e37a80678df2019e21a806794f6019e369806783ae019e0338ada80d32b94034c0d300d3047c034ce0d00d32b2c034c6f900d3344c034c58d00d30ba4034c06903370cac0cdcd050337346c0cdcd3b033723340cdc5d10337089c0cdc17303371b440cdc7ef03371b6c0cdc6d703373eac0cdcf9703371bc40cdc6ed03371bd40cdcadf03373c640cdcaad03372afc0cdcae7033702cc0cdc22503370ee40cdcadb0337397c0cdc98103371ba40cdc7ab0337019c0cdcd35033729e40cdc33d033702d40cdc389033736940cdcd93033713340cdcd9f033736ac0cdc63b033718d40cdc38303370e040cdc00b03370b040cdc6970337350c0cdc2d3033703240cdc74903371a8c0cdce93033708dc0cdc25d033709bc0cdcdd503371d0c0cd422582e6089637c82258de2089657282259596089611382258da208963f782258dda089637a8225904a089653c822585a6089656e8225861a089603388d681a72b7c069cacb01a71be4069cd1301a71634069c06901a70cac069cd0501a7346c069cc6301a705cc069c22701a71bc4069c6ed01a71bd4069c43501a7))))) (q (q (q (ReplayFast.packedGroup 6 0x50631a81418c86050646c814181b6050600f81418c7a05060058141825605060bf81418656050668281419a36050669a8141921a05066cd81418c62050632081419206050604981419caa05060c6814192420506429814186c205060c9818282472b4c091c8190651046e15681a281e305a470640e982d22b52072c16f01cb03f40c0404b839e012a071c381058103461b180d18b9e03466d180d18c72034631d80d19b5a03466cf80d18b1a03461b880d19a0a0892064c2410e0902be0fa80af83de02be4dd80af9356170a047c70d011f1b743514077842a1d2a036c9e9102d016e03b8ae480632224018c0e915a100460b2801195be0046047801180620046002801181920046564801180aa00460088ada80ab02bc5654011806200463598011811e00465658011819200465648011800a0046008805594b2015602a805b8e32016e390805b8dd2016e036805b8076016e200805b9402016e572805b8112016e02d80d181a2038e13380e395ce038e35780e3855e038e26680e383fe038e1db80e384c6038e45480e38e16038e180825881a32964068c735054501b60a98ad480ab06dc02ac1cb00ab076c02ac05500db01b4068c2a501a3111c071406d80aa071202dcacb00b7016c036c6e700db14dc2974011806200463598011811e004606480119592004603e801195960046008806d95ba01b6002806d95ca01b6072806d8a4201b61d8806d876e01b629a806d84e201b6088806d8dce01b602b806d862e01b656a806d8c4201b603680d181a203c652c80f18eea03c62dc80f1802a0a12068c06d01a32b94068c03101a3023c068cacb01a30324068cac901a30014068c01101a32b74068c0e501a31484068c3b101a30edc068c27101a31b9c068c71901a31c84068c6e901a32ab4068c03101a3023c068c0c901a32b24068cacb01a30014068c01101a32b74068c0e501a31484068c3b101a314d4068c11101a3015c068c31701a32b54068c6b301a32b9c068c2af01a3098c382406d806201b6047806d80fa01b6565806d95ca01b6064806d959201b6002806d802201b656e806d81ca01b6290806d876201b61db806d84e201b6373806d8a6a01b6088806d80ae01b618b806d95aa01b6310806d877601b60db806d839601b60ed806d81a201b63b1806d84c601b6157806d888e01b6573806d80da03c63e980f194be03c61af80f1853603c63bb80f1826a03c624180f18eea03c60b580f184be03c639080f18f7203c637480f18dc62342068c03101a3023c068c07d01a32b2c068cae501a30324068cac901a30014068c01101a32b74068c0e501a31484068c3b101a30edc068c27101a31b9c068c53501a30444068c05701a30c5c068c62101a31acc068c0d101e32604078c97501e31a8c078ca5901e32604078c97501e30fb4078c77d01e31ddc3f740d18062034604780d19596034657280d18192034656480d1800a034600880d195ba034607280d18a4203461d880d18a6a034608880d18d661382064c0f9032d023e04780c982d22b52047cad3011f0a94047c169011f05941704071955601c202ac05515bd01c64da8a7a80bf26d402fcaab150500ee146811e806305a4018c0310077017c5694031959e00c60b4803195aa00c601d8031806201c60fd8071828201c603e807194b201c614880718802078a01dc1690077017c01dcad30075017e0b2862080772b3c01dc03b00bf2b2402fc19900bf2b9402fc4b900bf08d402fc0bf00bf059402fcacb00bf0edc02fc1f100bf043402fc4f300bf019402fc4f700bf094402fc11b00bf071c02fc26300bf0644064403b95ca00ee567803b897200ee0b4803b828200ee7d5803b9c1a00ee6a1803b9b2600ee00f803b802200ee749803b95ba00ee0e1803b8c5600ee195803b83b600ee0db803b830200ee068803b857a00ee1df803b95be00ee78c803b95a600ee6e9803b8d1e00ee52c803b8b9a00ee415803b9b4600ee7b6803b8c9e00ee1c9803b801600ee565803b98c600ee0b2803b911200ee1db803b805200ee27a803b855a00ee0d1803b868a00ee078803b9a7600ee15c803b8c8200ee6cf803b920600ee31d803b802e00ee323803b8c8600ee160803b91b200ee095803b9f2e00ee1bc803b819e00ee04e803b84ee1a72018c16900632b54018c14100630014018c271006300ec018cac9006300c402fc2af00bf0a9402fc44700bf2b9c02fcad300bf01f402fc07100bf048c127403b82d200ee56a803b833200ee038803b95a600ee0b2803a80632b94018c4d300630504018cacf006305a4018cad5006300c402fcad300bf07dc02fc2bd00bf100402fc4b700bf05ec02fc29100bf172402fc28f00bf146402fc51300bf20bc02fc30b00bd00c6572803189a600c60a08031959e00c60b4803195aa00c6008803195ba00c603e803194b200c61488031880200c61c48031857a00c60478031937600c64d58031872600c603880318e7600c639f80318e7a00c63b380318faa00c610f80318d4a00c60d78031806206e60dc870c80e32b94038c23500e302fc038c16500e1023e567808f82d2023e56a808f8282023e52c808f8522023e200808f95ca023e269808f8122023e27e808f811e086656f82198fb208661338219877e0866149878c82832b3c0a0c28702832b4c0a0c07d0283) (ReplayFast.packedGroup 6 0x191c02dc2b900b70b0402dcd9f00b704ac02dc63500b7190c02dc8d900b7036c02dc2e700b7350c02dc05b01470cdc051c01b0147240c051c3ff01470544051c1df0e71023e0cc8484810703a4041c1650335016e7cb805b81e2016e173805b813e016e34e805b860e016e486805b9b36016e318805b8c82016e481805b9caa016e0a8805b8106016e3d5805b86c2016e181892e808f0834023c9ab0d45008657280218d66008621a80218866008602380219baa0086010805b8352016e4d5808e80432b7c010c1f50041011e57280478852011e0ea80478802011e56f8047831a011e72f80479e32011e023805b83ea0082023c0f1008f0b54023cd43008f1734023cda3008f007c023c58d008f2b94023c433008f344c023c2e9008f34e4023c371008f367c023c63b008f0e0c023c00b008f191c023c2c1008f04ac023c435008f0114023ca03008f02d4023c6b3008f072c023c181008f06a4023c5bd008f08cc023c2d3008f237c023c009008f26ac023ce93008f1e34023c749008f0074023c26f008f09b4023ce7b008f29ec023c125008f0504023c157008f062c023cc7d008f03b42cc404582ca01160238045808a2b4a023c0e9008f05a4023c0e7008f2b6c023c461008f1884023c19b008f1504023cae7008f2b44023c1a9008f0844064404582d20116074804582ca0116073804595b601163598045816a01160228047841e011e4ba80478192011e5738047808e016e02d80a395a2028e08480a38dba028e2cc80a385ba028e0b780a394d60c6a02dc16900b703a402dcae700b7039c02dcadb00b725d402dcae500b71acc02dc40100b7016c051c2af01471abc051c2dd0147098c051c8bf0147141c051cacb014703dc051c08901470edc051c1610e15011e074804782d2011e57280478ede011e051804795a2011e3728047855e011e00782dc808b03a4022c165008b2b94022c6b3008b1004022c045008f04d4023c777008f1dbc023c0c9008f0a0c023cad1008f2b9c023c009008f0abc023c4cd008f098c023c4ff008f0e24023c42903410116023804594d60112023c0e9008f0594023c6b3008f111c023c263008f1044023c0ff008d0426074810983d6042607f81a681cf10040c640e1838a36b2064c01115bd012e359822a80230324008c04b0023280c008c1230023071c008c4010023100c008c6b300232b94008c16b00232b2c008c1e1002313f4008c82500232b6c008c48300230044070cad101c3170c070c70501c32764070c25301c309ac070c9d701c3161c070401181d20046565801182d600460fe801182ca00463598011835a004655680118022039e37080e784e6039e28580e78252039e56e80e7828e039e3f780e7848e039e0ba80e78e16039e0738108828f1acc0a3c1dd028f05ec0a3c2d7028f091c0a3c9df028f27740a3cac9028f0c9c38540c98096032650180c9824603260e380c98802032620180c98d6603260d680c9955a03260b280c9959603260f080c989fa032641280c995b6032624180c9839e032613980c98a160326064814795a2051e35781478af6051e534814794d6051e16b81478356051e564814782ea051e0738520819302d4064c5c3019303240a3ca4d028f051c55341cf816a073e00881cf949e073e56881cf954e073e0a380c8838f03a40e3c1650335048e074812382ca048e0cd81238096048e50181238776048e55681238802048e565812383c2048e56d812386be048e5728123835a048e1cc812395ba048e398812382d6048e0fe8123838e048e35981238246073e26b81cf839e076e0ee81db92ea076a0eec28303bb09ac3a441db82d2076e07481db82ca076e35981db848e076e4ef81db85ae076e3a081db9592076e07f81db85b6076e19381db83de1c2a0e7c0e9039f0ddc0e7c3e3039f26ac0e7c7ef039f12940e7c6e9039f091c1e6412381d2048e02581239406048e20081238776048e55681239596048e0f0812395b6048e0d681238e62048e0e381238d66048e57281238246073e1f181cf9356073e53481cf8fde073e1ae81cf8dd2073e45481cf95a2073e00881cf84e6073e50e81cf82ea073e42781cf8af6073e07381cf8e5e073e1808424824705a4091c04b02472ab4091ca03024706b4091c1650247048c0e7c1cf03b7099c0edc5c9000d073e0b481cf94d6073e31081cf88c215e2091c0e902471acc091c78f02472b4c091ca5102472a9c091c123039f2b440e7c011039f09cc0e7ca1d0d45048e5108122838f012c0e3ca03038f2ab40e3cae5038f13640e3c9b5038f1d940e3c1c7039f2b940e7c401039f1d6c0e7c825039f10c416541c78776071e0d681c78e620772061cae50187030c0e3c165038f2b940e3c3b1038f13f40e3c09b0a41030e13880c387b6030a025c0e9009702d4025c6b30097072c025c1c700972b4c025ca510097012c3c740c3876e030a0e5c1c90289071e07481c795a2088a0e2c2551b55070e078890a8373011c0dcc0ff0e8106de0c7845e835f06140d7c1f9081d065e07481978032003a0c9c0e903270bcc0c9c1f50327207c169407f80fe2b920c6c1e11595060e0da88f482ff12fc14e417b82ca05ee07f817b84c61d020a9c3d104e1050607881418b9a05066d181418c72050632381418582050617481419a7205061b881419b3e)) (q (ReplayFast.packedGroup 6 0x83e123812c815736ac055c1db0157084c56f40a584262b7a042c085014b0294055c0ab0aad023e564808f8d6a023a0cfc081106d037e07680df8b1a037e68280df9a36037e69a80df921a037e6cd80df8c62037e0cf80df81be36aa05cc0ed0173341405ccd1b017334d405cc90d0173173405cc5d101730d8c05ccd3901730dc405ccda50173048c05cc6390173039c05cc12b0173036c05cc2e70173397c05ccadb0173214c05cc8e101731dac05cc029017309cc05cc3310171054e565815395a2054e1bc815382ea054a0f4c2f703d32b2c0f4c27103d302c403041d78d422b7a0cac11f032b2e2c143415182ae054622c828a820f2b7c083c1c7048103ae08380eb847603ae3d980eb837e09a2000c1df00030dd400040cf8eb6033e06780ea81d305d4074c1db04c101be0f4806f841e01be108806f94a21e22032c19900cb1b0c3a54053886a014e4c3805383ae2b6a01bc0c1006f06dc01bc511006f00dc029c0cf00a705b4029c17b02a1012e025805385ee014e565805381ae014e12382d2809701bc025c19500972b44025c1df00972b3c025c6b300970a34025c04b00a72b6c029c23300a7014c3a0404b80de012e567804b81d2012e565804b851a012e0258065861e019605f806582c20192146cadf051b07d410a40e9959e03a656f80e9851a03a6074828f83ea0852146c21b008903a656780e98d6603a60ef8740807700ec07440af815e03a20b4c169068d03c607480f182d20b6a012c0f100490a1e01d80e885070a44074427f88da03a20cdc19b01d109de0b48620805b00b4074420182d20802082cf97020905de078817680d301a4074422181d208860b48220807b00f4074424b849603a203cc07901d102f607880bc849b03a4126c169049907060e080e8823b03c408e414f81e2053a059cf97016509ce078890284db03c4161426b88ea03a2133c6cd01d1097e0b4862084b31e3c0744253917203a2128c69b01d1005600a80e8849f05a4249424785f203a2120c31901d107660ec80e8846b111c07441ef83de03a2115c85901d1001e0b48006844f1b3c07440f381e203ca112cf970d39088e07882aa843f03c41b042198bb603a210ac2f301d1084e17580e883ff0acc07441fb855203a20f9c1f301d107b60f680e882bf057c07441f7854a03a20f5c2d101d1077615a80e883b70abc07441d582d20b720e7c16905c5072e0b48728839305a417041c783de03a20e2c1df038b014c0e2c6ef038b1bac3a041ab9e0e070a0d0c2270e0902b60568ac8832b05a40cac1650c4101be0b4806f81d201be0f7806e824f2b3c093418d89722b920c5c4b715c905fe2658ae482f70ec45724175899a2b920b8c42315c905b61db8ae482c30ee4572415788522b9206cc0d9159d031e0fa80c6816f02dc5674151854e2b3a0a4c1b502e1019e2e4834280af015c033414789a22b9201fc03f159d05161ed817e81170664045414183920512009cf97002719d400941359f2e0522005c0f100170e0c005412381e2048e327800a821303c4084c63d0015004e7cb8013859a004a07bc359065503b6315832a81c703c407140e781e2112a05dc0f106fd028e078891081432afc08f4085814a02162b280858142155a023c169008f03c4023c0e5008f397c023cadb008f1634023c2e9008f34ec023c8cd008f350c023c371008f3694023c5d1008f18e4023c383008f002c023cadf008f3c64023c20d008f1eac023cd35008f2434023cda1008f18d4023c381008f0b04023c12b008f0804023c0f1008f26ac023c6b3008f350c023c1f5008f0a14023c129008f011c042c26d010b09bc042ce93010b3754042ca7b010b29e4042ce7b010b0494042c2d51225003e0b4800f81d2003e359800f8576003e0fa800f801e02160cb8085832a021617880858dba0216057821280fb172453d405b8d66016e07f80ba807f1acc04240319f2e00c60b4803181d200c6569803195a200c6573803195ca00c604f8031880200c602280319f5600c656580318d3a00c601f803183de00c62018031886600c6018805b89fe016e355805b8906016e1e3805b8f4a016e0b682dc807f03c401fc401007f02d401fcad3007f2b4401fc76f007f2b2c01fc1e1007f397c01fcadb007f1acc01fc1cb007f060401fcc63007f0c4401fc62b007f0cac01fc58d007f341401fcdd3007f0b5401fc01f007f36ac01fc63d007f002c01fc03f00b71a3c02dc06b00b7368c02dc63900b7191c02dc2c100b704ac02dcd3900b7344c02dcd1b00b70ae402dcd9f00b718d402dc64300b7236402dc0db00b70b9c02dc05b00fb01f4051c21f014709fc051c7190147350c08e405b81e2016e569805b8622016e315805b8656016e568805b8b1a016e682805b9a36016e6d5805b9ba6016e089805b857e016e014805b90a6016e198805b85da1daa018cf97006303c4018cdd300630b54018c01f006336ac018c63d0063002c018cad300630c44018c62b00630cac018cabf00631634018cd05006302d4018c315006300fc018cf1900632b9c018ca0300632b94018cacb00630edc018c935006300c402dc40100b7078402dc07f00b729c402dc12500b7280402dcfab00b7027c02dc69d00b729bc02dc68f00b71acc02dc06b00b734e402dcc6300b7368c02dc02900b718e402dc29700b7) (q (ReplayFast.packedGroup 6 0x2b4c01dc311007703b401dc0d10077076c01dcad10077163401dcc6300771a3c01dc0390077038c01dc12b007708d401dc0cd0077079c01dc191007700f401dc2d300773a4c01d403d83ea090201dcd430077344c01dcad300770c4401dc0ed0077034401dc0e300771a3c01dc2d3007700ec01ec33915b900ee3a0803b84ba00ee11b803b9a8600ee689803b95a600ee6e9803b862200ee38a803b819600ee06f803b8b0e00ee3a181c2806b05940e4400d95be0036109800d95be0036006803583ea0902007c07d000d003611a800d820e0036565800d81c2003640f800d95be00360cc800d8b220036001800d8e96003617d800d84b600360d8800d802a00360ec800d823e0036003800d8e160036534800d886a00364ba800d82760036374800d89fe0036048800d84ca0036313800d80ce00360be800d8906003610c800d8a62003601e800d87360036573800d8ea6003605f800d81820572001c003001b2b24006c6bb001b0384006c591001b2b7c006c107001b0664006c241001b07d409640038006003656f800d816a003608f800d955a0036573800d9596003640f800d8076003600a800d84260036120800d84d600360fa81b880132b7c004c2d3001307d41204003800600260b2802c8007003c001c00d00072b9c001c00900072b7c001c0b500070384001cacb0007041c001c035000707d4001c12900072b74001c2f10007059c001caad0007084c001c0c30007000c030c04f00c30234030cad100c321c4030c061014b26ec052c267150502360b2808d820e023637381a080c32b7c030caad00c3013c030c1f500c321c4030c19700c3094c030c9bb00c31bf4030c29500c3218c197404f949a013e4d58a82806b2b7c120400f9596003e0608332801b0034007cadd001f091c094400d9a860036565800d80fe0036004800d8182003678c800d81c20036055800d98c60036083800d9a26003622d800d82a20036296800d82ce00360ac800d87b60036080800d87d20036030800d826200362c6800d81ee0036014800d80c6003620e800d85d20036107800d9a0a0036198800d9186003619c800d8b9e003600d800d9a36003626f800d9a72003601c800d8ba2003617f800d85fa003619e800d921a00366ce800d9b4a0036318800d8c72003605d800d86d20036005800d81c60036139800d8256003606d800d8126003672a800d85ce0036744800d801e003601a800d95a60036027800d8ede003627f800d886a0036046800d839600360e7800d894a00360af800d820600360ff800c811b07d4046c0af037100d60fd80a4801f0544007cacb001f0304007c07f001f0024007c45b001f0564007c061001f018c007c339001f14b4007c3db001f04c4007cd43001f041c007cd13001f318c007c167001f0404007c58d001f230c007c039001f02ac007c3e9001f03dc007cd05001f346c007c029001f0cc4007c4df001f2434007c0e1001f083c007c01b001f0bf4007cd9d001f18c4007c0bb001f0ba4007c5cf001f34e4007c33d001f3694007c639001f038c007c0db001f3a24007c5d1001f002c007c12b001f0b9c007c2ff001f0da4007c273001f3954007c093001f3c64007c4fd001f04ec007c04f001f0804007c00f006b07d401ac0af006b20dc01ac057006b207401ac081006b00d4085404f9d0a013e1c7804f885a013e7b6804f95a6013e6e9804f834e013e10f804f81ca013e08a804f809e0236046810f813e043e09a810f859e043e328810f9d26043e12382d2811b1514046c165039100260708009959600260838009903e00260d780098012023603f808d8a0e0236080808d83420236119808d838a023656e808d82a202360a9808d83d202360b6814480130024046cae7011b02d4046c5c900bd0026004808d95960236060808d847a0236101808d9596023640f808d8b92023656f808d816a023612c808d8426023613c808d8832023604687b280df090c037c3e504f900260d780099596002640f800985e2002657380098b92002656f8009816a00260708009820e00260c28009831e0026004806f84fa01be0a3806f82e201be568806f89fe01be087806f834201be253806f96d601be556806f815e2a0a004c1af00132b2c004c81f00132b9c004c5c900132b7c004c0e100130024037c50d00df143c037c16500df0964037c21300df01bc11dc79d0477023420c406f95a601be565806f80de08ee374823b847609561a58255834e2b4211dcacb0477030411dc4e1022106be56f81af83ea09020a9c50500c50406568810183b6054a070cacb01c3078456d409b8136042a055cacb015702ac070c1e101c3038456d40ab8156040657381018802040617b819481c336b4070cdab01c306bc070c0e102030e6c080c245020305940e440e1959603860d780e1820203860fa80e1903e038608380e18182038656480e18b22038638280e1886a038627f80e181c208ee1098ade820336ac080cdad0203072c080c1cf02030954080c245020313f4080c101073506be0d7823b83ea0b920d7cdab035f02ac0d7cae7035f02d40d7c195035f2b2c0d7c107035f207c0d7cdad035f083c0d7cac9035f03040d7c1af0477051c11dc1a1047708cc11dc1c504772b7411dc151047709f411dc0510477059411dc6e70185083e0cc820f8b22) (ReplayFast.packedGroup 6 0x965658025903e00961018025846a0096003802580060096034802585a6009656e802582ce009605b844280370f8c01a401395ce004e18980139596004e40f80138406004e00380138006004e0708013820e004e38280138b22004e2cb80138b0e004e44580139592004e0608013836e004e009801b80360096012802b805600b6016803582b61d02016cacb005b000c016c81f005b001c016c741005b1d24016c1df005b1ee4016cadd005b2b4c016c127005b00dc0ac402b959600ae0bd802b813613f2012c003004b08c4012c05d004b2b2c012cadf004b001c012ca6d004b04f4012c585004b009c012c1f1004b05c4012c193004b09f4012cadd004b0144012c1650591006e565801b800e006e001801b803600961f1802594da0096012802b83be00ae39d802b95ba00ae3aa802b858a00ae09380c2804b2b2c012c003004b207c012c007004b1d2c012c7b9004b2b4c012c127004b00dc012c04b004b14b4012cadd004b0f54061401b9596006e40f801b8e82006e16f801b83661d22009c1cd06bd003e0b2802c801b07ec006cdd3001b02ac006c003001b364c006cad3001b041c006cd13001b1634006c2e9001b0c44006c0ed001b3414006cd1b001b34ec006c2b9001b367c006c635001b028c006c023001b039c006c0db001b080c006c007001b2b2c006c81f001b1a3c006cd43001b0cdc006c273001b024c006ce8b001b0094006c1c1001b0034007c8b5001f00d4007c03b001f3a4c007c01b001f004c007c531001f07c4007c3e5001d004e0fd80139ba6004e05580138006004e6c9801395a6004e08380139a26004e17480138622004e07680139a0a004e68d80139a76004e15c80139b3e004e31a80138146004e011801381ce004e06d8013866e004e13980138126004e74580138cb2004e003801388b6004e565801383c2004e72f8013885a004e7b680138d1e004e03f80139e32004e56f801398c6004e296801382ce004e0ac80138162004e13d8013840a004e02480138086004e11880138052004e198801389c6004e19280138b06004e10f8013822a004e74380138cae004e01580138c02004e1a68013880a004e7908013802600f62e9803d9cf200f619c803d867e00f6031803d82ae00f61f2803d8a7e12a2015cdd300572b4c015c68f00570c44015c0f300570c84015c02b0511006e003801b88b6006e565801b83c2006e72f801b885a006e03f801b8006006e6c9801b8156006e631801b820e006e689801b9592006e060801b836e006e118801b80ba006a01dcacb0077207c01dc24705a5006e031801b82a6006e20e801a806b2b7401ac24705a5006e296801b9eda006e6a1801b9e32006e0b3801b8672006e0ac801b84f6006e742801b803600d61c7803581e600d611180358ba600d673480359d0200d61c68035869a00d620280359e4200d600980359d2600d61a48035818a0b4a009cf1900272b7c009c38500273c7c009c42700270b3c009c1350027004c01ac09f006b10dc01ac821006b0a6478e402582ca00b2011c63b0047368c011c68f0045003e03f800f82a6003e283800f80ba045a006c003001b364c006c01f001b02ac006c1fb001b374c006c109001b041c006cd13001b1634006c2e9001b2b4c006c68f001b01ac006cda3001b18e4006c0e7001b04ac006c311001b03b4006cd05001b346c006cd3b001b0ae4006cd9f001b18d4006c0a3001b036c006c2e7001b2b2c006c0e1001b0784006ce5f001b207c006cf19001b001c006cc63001b0cdc006c273001b024c006ce55001b3a2c006c00d001f00a4007c331001f138c007c325001f160c007c21f001f0454007c921001f3a1c007cf07001f0e3c007c543001f07c4007c4ff001f0094007c435001f1644007c2470e09003613d800d82260036283800d829200360c1800d906a0036296800d83ae003622d8142800f000c003cd93000f007c003c0ab000f318c003cacb000f041c003cd13000f3eac003c00d000f2b24003c0c1000f08c4003c39b000f350c003c185000f063c003c035000f2b7c003cf19000f1e4c003c03d000f1634003c2e9000f173c003cda3000f18e4003c00b000f003c003c1fb000f00ec003c063000f2b4c003cdd3000f0054003c9b5000f26fc003c8c3000f0c44003c0e7000f001c030cadd00c33a4c030c0df00c300e4030c12b00c314ec030c53900c30ce4030c1ab0165003e2c6800f85d2003e2e7800f9b46003e00f800f8016003e11a800f9f56003e631800f9596003e573800f813a003e0ca800f955a003e410800f844a003e003800f801e018613c8061937601864da8061937e018656980619ba601864828061873a01867b6806195ba0186749806186220186073806185420186340806181be018601c80618256018613e80618672070a01ecfab007b364c01ecad1007b0af401ec227007b076c01ec23f007b20ac01ecae7007b027401eccfb007b3db401ec821007b089401ec14f0d0100ee56f803b9e3200ee565803b800600ee006803b959200ee060803b846200ee0c8803b807600f614282408077003401dcac90077000c01dcacb0077030401dc2310077061401dc18f0077038401dc0630077003c01dc1250077364c01dc01f007702ac01dc035007707ec01dcdd30077042401dcd430077041c01dcd130077)))) (q (q (ReplayFast.packedGroup 6 0x60038001801a000656e800183be0006000800f82ca003e05f800f8396003e0fa800f84ae003e186800f8542003e564800f84fa003e09f800f82f6003e0bf800f826e003e086800f891a0742006c007001b364c006c107001b344c006cc63001b000c006c18d001b2b2c006c1bb001b03dc006c363001b350c006c5cf001b368c006c01f001b0344006c00b001b02ac006c68f001b34e4006c371001b367c006c635001b038c006c12b001b0c44006c029001b06f4006c0bb001b036c006c2e7001b0ab4006cd1b001b1004006c2f7001b0654006cae7001b047c006c015001b0a0c006c18b001b0034007c1df001f221c007c001001f0594007ce89001f02fc007c1cb001f093c007c1f5001f095c007c0d9001f374c007c337001f0c34007c2a1001f0624007c2c9001f09cc007cac9001f09f4007c059001f024c007c01d001f397c007ce85001f2b7c007c0bd001f03cc007c38f001f0494007c115013100366c9800d98c60036001800d831a0036565800d8376003607b800d820e0036689800d9a860036068800d815600361b1800d8d1e003669c800d86e200366cf800d8c6a0036071800d86220036014800d837a003605d800d81b600362e7800d9b46003600f800d80160036095800d855a003668d800d85ee00367d5800d880200360ca800d95ce003608f800d802a0036141800d9d2600360b2800d839200360e5800d849a0036110800d849e00360ee800d83ea00360f9800d95a200366e9800d866e0036186800d8b1a0036139800d95920036198800d81260036060800d89c60036192800d8b06003610f800d822a0036006800f8562004a006cacb001b0134006c0d50221001e003800d82ca072a003cd93000f041c003cd13000f318c003c003000f0634003cacb000f06ec003c0f7000f0d8c003cd43000f173c003cda3000f007c003c0d1000f002c003c0ab000f1a3c003cd39000f0dc4003cd9f000f18d4003c0e3000f04ac003c311000f00a4003c1bd000f02ec003c0db000f0b9c003c401000f0bdc003c283000f295c003c195000f1724003cae7000f047c003c015000f07d4003c1f3000f07b4003c30d000f2b24003c0c1000f001c006cad1001b1634006c331001b138c006c2c7001b0c94006c273001b160c006c093001b3a2c006c00d001f0774007c1fb001f07ac007cdd3001f087c007c115001f3a1c007c38f001f003c00dcadd00370b4c00dc1df0037130400dc6b700370b2400dc05900372b6c00dce5f003705dc00dc0990037049456f400f822a003e08f800f802a003e186800f9592003e573800f88ce003e7d5800f8672003e229800f801e006e7498013825e0412007cacb001f0b4c007c0ef001f1304007c723001f0b24007c44f001f0134196400d84a2047a003c5c9000f089c13a40038156000e63180039596000e08380039a26000e00180079b26001e006800795a2001e44480078112001e41c800781ee001e00980079eda001e003800f8202003e058800f84e2003e573800f813a003e118800f8736003e177800f83e2003e0b6800f8322003e0fc800f95a6003e6e9800f8486003e124800f8c1e003e067800f8622003e0e7800f99f6003e0ab800f9186003e014800f83ea003e56f800f9e32003e198800f8f26003e08d800f9a86003e410800f89c6003e19b800f829e003e068800f837a003e01c800f864a003e139800f8d02003e073800f8176003e2c1800f8126003e72a800f826a003e06d800f843e003e745800f859e003e169800f95ba003e749800f8672245a003c007001f05940e54007801a001e56880078036001e0fb800795a6001e003800f8006003e070800f9596003e083800f83ea003e40f800f801e009601280278736009e063802783c6009e060802783b2009e07a80279592009e35880278b22009e17a870a804b0034012cad1004b051c012c1f900dd006e0b281c880272b7c009c00300270034009cad100270594125400d801a004e1098ade801f0144007c2d315b90036006800f9596003e001800f8736003e060800f9592003e0cc800f817e003e070800f8472003e0c8800f815a003e56e800f8b22003e003800f820e003e0b2800f893e003e382800f886a003e4ba800f8122003e058800f858a003e569800f8d620c32006cadf001b0034007c1f504810036006800f95ce003e56f800f955a003e565800f903e003e0078013801a004e5738013846a004e56f8013800e004e0708013820e004e009801b86ee006e455801b8d42006e00d802582ca009656580258182009656e8025903e0096003802581c2009608380258232009601280278e0a009e44580279136009e088802782da009e02180278592009e4698158804b0384012cacb004b2604012c975004b04ec012c16d0049006e56f801b9162006e1bb801b95ce006e564801b8b22006e0cc801b8e0a006e21a801b9302006e430801b804e006e254801b811e006e2b8801b82aa006e07d801b835a006e0b580a880272b2c009c81f00270034009cae700270914009c203002708d4009cadf0027001c009c0e10027004c00dc435003705cc00dc981003725d400dc625003704ec00dc0910037009c00dc731003705b400dc7530037245400dc90f0037006c015c02500572b24015c19900570c24015c08f00571354015c83f0349) (ReplayFast.packedGroup 6 0x78401dcadf00773c6401dc3310077074c01dc2070077397c01dc821007736b402e4035804609da016c005005b2b9c016ca51050d008e002802395ce008e56880238076008e40c8023803a008e00a802380b2008e015802394a2008e017802380fa008e36880238e32008e0df80a6803708a4031400f805e0112002cadf000b006c002cacb000b003c002c01d000b1004002c175000b13fc002c435000b1abc002c16d000b076c002c1e1000b2b6c002c013000b01fc002c00500472b24011c02f004700c4011c1650047098c011c1d5004701d4011c4950047126c011c48d00470214011c27100471b9c382400f9b56003e009800f9a26003e188800f81da003e568800f8b1a003e682800f9a36003e00d800f8802003e565800f83c2003e56d800f803a003e02c800f805a003e017800f801e008e02380238106012a007c01b001f00bc007cad1001f0074007c059001f00ac007c03b001f008c007cf19001f2b7c007c00f006b081c01ac71900f900b600d802d805e00c2011c01b0047008c016c031005b00bc00d402395be008e02d8023803a008e3b280239056008e4da80238e92008e3f5802c8037006c011c01515a1006e0ed801b95be084a003c06b1d25001656f8005800a001e026800795a2001e0ed800782ca001e0cc800783aa001e0fa800780ca001e021800782ea001e01a8007804e001e0b5800783fa001e56580078416001e3f4800780ce001e20080078436001e1328007880e001e357800785ea001e56d80078776001e2c880078242001e453807a800b0014003cad1000f076c003c1650035001600380048013002401140878012037a032c0650009011e02380048023004400240818192001202dc05b00090116022800480fb03240024031808a0012007c03100090006000871a8017003c00540218042001203cc00f024501d60b4800480e700241a2406f84fe0012035c129000901a6000814080cf000439940178012005a031c78900090186004814e80bb00241364059800222ca02bc001063d0146000831c809b000418a404b91520012024c1a90009010e16b8004808300043b8403f8012160a01ec6b3000900ee3b78004806f1ddc00240358d760012019ca03000900be5008004805b00042cc402b82de0012013c0f9000900960048d9e803f00246d1401d8d66001200dc1ef03a9006600280198002006607e8280802b000401f401395be004e0e38214801f007c004c0011b210016567800080070a5c001c1a315a1000600180018802000617b8001800200160ca8ae68003000c000c2f700031004000c11f00030054000c001000b0bec002c1f5000b05940e54001959200060b2800180060006200800185ee00060ca80019f56000600480018166000604f8001844a000608f8001802a000614180019a8600060008005836a0016099800580ea00160398005800a003e0c6800f8156003e631800f9596003e083800f9a26003e0e4800f8396003e127800f849a003e115800f83ea003e569800f9ba6003e568800f8d1e003e0ce800f8b1a003e01c800f8146003e00780139e32004e076801386c6004e6a180138b9e004e2e880139ba6004e084801395a6004e34780139a72004e1b880139b4a004e31c801381ce004e09580138b1a004e68280139a36004e0fa80138172004e0a580139b26004e19b8013823a004e139801383ca004e06983fe801f2b2c007c1610de50026001800985ee0026200800981422b7a000c0ab0003041c000cd130003318c000c00300030634000cacb000306ec000c0f700030004004c21d00130bdc004c4010013047c004cadf00132ab4004cae700130034004c58d00133414004cd1b00130d8c004cd3b0013004c004c2b900130c44004c02900130cc4004c16300133684004c6350013006c004c1fb0013374c004c0a300131dbc004c1c1001301e4004c2350013003c004cac900133eac004c09f00130894004c0a100133c64004c22f001308b4004cd4300131acc004c01500131a3c004c0eb0013079c004c1a70013002400cc019003b0f1c00ec0e5003b09a400ecadd003b0a5400ec29f003b02e400ec081003b09c400ec161003b016400ec0410065006e188801b8b1a006e001801b85ee006e7d5801b8802006e08f801b95be006e556801b813e006e112801b95ce006e050801b9e32006e117801b845a006e055801b98c6006e565801b820e006e689801b839e006e359801b9a86006e0d3801b8506006e00a801b810e006e347801b81ca006e134801b84fe006e142801b8116006e3f9801b9ba6006e05180b880272b2c009c00300271004009c2f700270004009cadf00270634009c21d0027047c009caad00272b9c009c00d0027003c009cac9002708bc009c22d0027062c009cad3002707ec009c201002707d4009c6b300270a0c009c015002704a4009c7490027015c009c5c9002709fc009c81d00272b74009c0950027022c009c02f00270374009c19f15b5003e08f800f955a003e573800f800e003e569800f83f60942006cad1001b1b7c07440078d76001e07c81a68003000c000c2f700031004000c11f00032b2c000c19500032b9c000c001000f2b4c003c1fb04a1000600180018802000617b8001850600062e48001832a00065738001823e000600a8001831600060c680019596)) (q (ReplayFast.packedGroup 5 0xcc001cadf00070594001cacb0007066c001c0f1000700bc001c00b0007000c002c9b5000b2afc002c401000b0014003c1c7000f00f4003c053000f2b6c003c06d0745000e5738003800e000a005c009001700bc005c1650017066c005c01100170844005c01300170014005cadb00170124005cad104bd000e00480038802000e01780038062000e7d5800380fe000e0fd80038026000e05980038006002e568800b8d5e002e362800b82da002e28a800b84120032001c0090007000c005c1f5001700bc005c4010017035c005cd4300170014005cadb0017344c005c58d001701a4005c87100170ba4005c1810017318c005c20d001726ac005c5cf00171eac005c74900173c64005c01f001734e4005c26f001701e4005c371001739ec005c025001718ec005c0e7001704ac005c00b001f061c007c16d001f04e4007c087001f00e40e1400b8012002e002800b80422b6a001c0031ba90026569800395be000e001800995b600265658009800a002600e800982c2002633f8009842a00260fa80098012002e0a6800b9592002e013800b8332002e03b805680130074004c2d315b90016565800588020782001cacb00070594001c00500072b9c001ca510007004c001c00b0007003c001c05f00073db4001c015000736b4001cd1300070c44001c0ed00070d8c001cc630007008c001c889000700a4001c2ad0007000c004cd3b00130ae4004c0250013002400bc035002f374c00bc0e7002f1a3c00bcd43002f005c00cc073003302ec00cc0db0033190400cc2730033024c00cce8b0033395400cc09d00332b7c00ccf190033208400ccaad00331a9c00cca830033013c00ccadd00333a4c00cc9bb0033220400cc65900330cc400cc0610033138c00cc325003300fc00cc21f0033045400cce870033006400dc02b0037025c00dc06700372b2400dc03700371fbc00dc78b0037215c00dc6810037171400dc13500370b3c00dc1790037194400dce5f00370cd402a4019800a006601a801980160066007801995ce0066528801995be00665568019950600664dd8019809e006600c801b835a006e00d825880170014005c0130017344c005c311001703b4005c3630017318c005c02300172224005c02900170ab4005c003001734ec005c2b900170094005c009001700d4005cdd30017039c005c68f0017350c005c017001701cc005c0bb0017036c005c641001709cc005c09300173a2c005c5cf0017007c005c00b005b04ac016c2e7005b0274016cae7005b3eac016c02d0077294401dc033007700bc01dc0810077089401dc401007701c401dc217007700dc01dc7190077) (q (ReplayFast.packedGroup 2 0x600e8001800e0006568800180820006000800b95be002e005800d83f60036573800d955a0036027800d8dd2003610a800d81fe0036057806e80172b7c10940078012001e0b28276800b000c002cadb000b2b2c002c161000b19fc002c005000f2b74003c14d000f0144564400580d600160b2819a8007) (ReplayFast.packedGroup 0 0x1200060018001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000010000000110022020100000100020001000000001100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000010000000110022020100000100020001000000001100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000010000000110022020100000100020001000000001100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 60, 96, 113, 128, 152, 161, 169, 173, 184, 188, 220, 248, 253] 0x2100000010000000110022020100000100020001000000001100100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

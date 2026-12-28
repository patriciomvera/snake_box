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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a664a8229992e08a6114827b987609ee62d827b84de09ee646827198f609c65938c7c84df318c6394229992e08a664a8229986208a658e8c32803f04ec00fc01f188104ee09d822984fa30aa09dc13b045309cc60d413b820604ee1148c0a802b03cc00a410381e6040e0818bf881e703cc09dc29317c903ce079813b805204ee136813b979e04ee5e8813b978e04ee5e4813b977204ee5d2813b973e04ee57e8ba0802b005409dc103027708a409dc01f027709f409dc2730277324c09dcc63027731cc09dcc91027731f409dcc7b02772fe409dcc0b0277306c09dcc2b0277310409dcc5b027730ec09dcc3d027730c409dcc33027730a409dcc190277302409dcbf702772fbc09dcbf1027704ec137c6611599007e00f826f84fa30b200fc01f04df09cc60e401f8452007e00f8c0c8453040c114c28717f9040e081822985262f9a081c0f3020709ec5ea40f3805203ce1388bba80532ecc014c2291769005600a802998ee318a00ac029002b0a1c00ac01f002b09f400ac273002b0a4c00ac271002b317400acc5f002b311c00acc49002b040c00acbe7002b2ff400acc0d002b307400acc2d002b30fc00acc41002b30c400acc2b002b306c00acc0b002b2fe400acbe5002b0054079cbbb01e72f3c079cbc701e703cc56540159766005600a8bb4820709ec081c27102072f4c081cbd502072f24081cbbb0207040c5da402984de00a613e802984e600a600f8029850e00a6149802984f600a6138802984da00a66218029988a00a66188029985a00a660e8029981a00a65fd802997fa00a65f7802997ce00a65e9802997aa00a65e38029977a00a60148295973e2e92143c293050f0a1c5f4429397ba0a4e1158bde84df09f4137c26f185d09f6610827d8006308a137c27304df09bc60f4273982209ce11e8c1284df007c137c26f181d007e14a801f850e007e5ff801f9802007e5f7801f97d2007e5ee801f803e2f7a137c26f04e70a54601426f84e609be1378bec84e709f4139c27317b509f6149827d84fa2f12149c29705270a4c5d842979f9e0a5e7e68b9c852b09bc14ac28717d509be139826f84de2f62139c27d04e709cc5e1427d852609f613e8bae85273f34149cfcb17350a1e137828784f62f5a137c27304df09bc5e0427384fa09ce1398bac84fb3f2c13ecfc9173109ee137827b84e22efa137c27304df09bc5d542739f9209ce7e38b9684e309bc138c26d175109be7e3826f9f8a2e52136cfc504db3f0c5c9426984d23dfa135cf7d04d32b847bc400b801638c2133c00b1c5d096e0058e2c84b3002c7154257801638a212ace2700172b5c71240098012002e5ae800a84a70024129cb5b0015001e004800796b2002a002c005000f2d4c0034251800a09465a88006849f0014127cb4f000d09260048249965e002a001c00500072c5c00340018002000e589800284870004121cb11000508fe000823f961e000a11ec001047b2c34001422b800208ae584800284530004114cb030005089e571822795b22bca112cae1044b2b5c578422395b2088e5718aee84432b5c110cae115d9087e4d1800a842f26840054213933e002a108c99d0015083e4cd800a841b26640054209932a002a103c993001508164b4800a83cf259c00541e592ca002a0f1c963001507864b0800a83bf257c00541dd92ba002a0edc959001507264a9800a8367253c00541b19296002a0d7c949001506ae4a2800a8353250c00541a5801606964a08008833f002c0cfc93f0011066e005819b927a00220cbc00b032f24ec00441958016065649c80088327002c0c9c93700110636485800683072414003417f91a6001a0bec8d1000d05ee466800682f3001c0bcc8c5000905de0038177918600120bac00702eb23040024173800e05ce45f800482e3001c0b8c8bd000905be003816f917600120b3c89b000505763a9800282af1d4400141558d42002a0a9c69f0015054634e800a82871a6c00541418d2e002a09fc695001504f62f080068273177c00341338bb6001a098c5d9000d04be2eb8006825b175400341258ba2001a08dc5cf000d04662d28002822b168c00141138b42000a082c57f0005040e2bb80028203113400440ff8896002207ec449001103ee223800881df111400440ed883a0022075c41b0011038620c800881ab103c00440d388120022066c009019b100c00540cb8012032e200800a816f0f4c00240b387a20012055c3cf000902a61e68004814f0f2c00240a587920012051c3c7000902861e28004813f0f0c002409d8782001204dc3a9000902661d38004812b0e8c002409387420012048c39f0009023e1ce8004811b0e6c002407f8732001203dc393000901e61c6800480ef0e2c002407587120012039c00500e70e1c0034071800a01c61c2800680df0014037c383000d01b6002806d8702001a035c00500d70dfc003405f800a017e1be800680ab0d9c000405386be0002027c35d0001012e0ef8000809305ec004404782e60022022c1710011010e0aa80008083029c002403f8146001201ec0a1000900ee04f800480730254000403181260002016c08f000100ae0468000804f01ec000402380ee000200fc071000100760368000803301ac00040178092000200ac0470001004e02280008023010c000400f807a0002006c0390001) (ReplayFast.packedGroup 6 0x10f6157843d95a210f6157843d855210f615b843d95a610f63b787da87cb0f9477b443b87ca3bd221ac3e51df110961f28efa88433d84210c47b1ec5107e55e841f947e10764f9841d93ea106e1188ace88331a240884415800e105220bc46f082f119c1124413900e20ca208c7f915a5103e2f5840f8c06088a132c26515a11036127840d895e0e5a205c74108171d2c205c20d078d10265678409896208c2193c32715b5101e57384078a9a101e1e7840788de08921ffc98907ff26341ffc3ff15b5101651f8405948210164f7840583be089a201c4a908072ccc2524395959e0e563d78395948a0e5651f839582aa0e5650b839488031a1456a43ff86de0c961928ada87fb1d041fec74b07fb08341fec9bd044d0c8e56d832386460ff65a3832687f70c8c56d43f9876a0fe61d6822087ef200441943f595aa0fd655a83f1901e20ca1f3cae707cf01fc1f3c08f0aa10ace55e82b2834f1b7c0d3c1a715a10f9677883e5800a3bca1f1c6ad0e1d0f4e25d83d3940a2b3a1e8c2af05c90f3e2a683cf81de15421e6c9bf14ed0f2e48c822287932a8457343c78e32089a1e2cacf078b1dbc3d743af94860ebe5c48a3e874b1dbc3d7417d855205f6152817d855605f61d2817c81db03b4112405b80b60ebe2c98ac8873723841cd43a595be0e9657383a595520e964f983a595a20e9650883a5874a0ebe4bf8a4a874b2b9c1d2c9f3074b2b441d2ca11074b23841d2c39b074b1dcc1d2c7db074b1af41d7417d855605f6152817d855205f6573817d955205f64f9817d95a205f6508817d82fa0e961d283c5949a0f1655183c5840e2a0a0becae702fb2b440beca1102fb0da40becaa902fb27cc0bec17d078b089c1e2ca4d078b2a8c1e2c207150505f6573817d955205f64f9817d95a205f6508817d949605f636e817d82fa0f163ee83c58ee60f1656f839b95ce0e6e554839b91d60e6a1e1c9c10787117c56e417d95ce05f6568817d82fe05f60be83c38fae0f0e0f18a9c8783129c1e0cb4d09450ebe08d87b28757058c16d43a983ea0ea6359870c874f243c11143a586d20e964b9822687470da41d0c6dd044d0e7e05d8acc873b18543ed439b84460e6e487839b949e2a821ccc973072b25fc1134393854a0e4e15f82ce872322cc56f438f94360e3e509838f95a20e3e26d8ae6871b02ec118438b8b7e2b721c4c6c507131abc11343878182041a1c2c6b7070b1aa411343838d0a0e0e5658383959a0e0e0448383817205121c0c50b07032984573437f95a60dfe52c837f8caa1fe21bec8f906fb23c41bec10706fb019456d437b8aa62b9a1bcc25304490dc611b8ace86db1544573436995a20da636883698ee21f721b3c9fd06cf130456743659f823f42143c2871d650d8e1438eb086c30a1c757435f850e3ab21aec2871d5509be1378d6886b309bc6b3434f84de35921a5c26f1ac50d261378d60868f09bc6af4015802a33e2078c0f119c10d0e0788cde868303c466e433f81e2336a194c0f119b108a61148cba863b08a465c4319845232da18bc22919690c4e1148cb2803f007c6544311803e329a09bc13719150c3e09b8c888207040c629430b82063142062c0c5186d0c260628c3484fb09f4613430784fa3092139c273182d0c161398c1481e703cc6034135826a2fd2181c13517e50a4e1498be285ff0a4c5f0402980522ee217dc029176d09b61368ba685bf09b45d242d99f862e4216bcad705fd08ee11d8ace85ab059456542cf90662b5201bc03715910b363b782cd8ef60b2e1318ad085932b3c163c6b30f510b064f98a46857b1b3c15ec6d9044d0ad657082b593ea1312159c9f3147d0ab65088a40854f2b5417042a395960a8e07282a381760a8e1d8810c85432b4c150c649054329643fa429f8daa0a7e3728226853b0bac18f429b93e60a6e4fa82368533294453d429788da0a5e23a8224852b2b3c14ac0bb046d0a1e753828780023aa2137cd5b04df090c6ae401f826e007e647801f803e09ba09dc0e7027703a409dcad10277088409dc61d0277093c1114137820604de09d8136803f04ec00fc01f18b5040e0628103820630e209dc103027704ec61e40c59862031661980bf817e031656680c58c02031656580c5818a2b2205fc0bf159504de62b813798de318a081c103026f09f46144103820604de1398c18820703cc081c103181103ce09a80f381e62fda09acbef026b2fc4045c08b026b1704566408b811604d62de8ac8802b03c400ac01519c503c666a80f18492335a00ac01501e3007c078c13b01e33344078ccbf01e3318c078c13501e331cc078cc5901e3316c078cc4701e330ec078cc3101e303c45654135845204d600a813581e604d6081813584e604d609d813584fa04d6668813598c604d66698135997604d613d8135994e04d66468135826e04d65fb8135981204d609a828798320a1e6148c3c84f732fc13dcc9504f72cac64b413581e604d6081813584e604d613e8135997e04d66468135991e04d663d813598fa04d6637813598ae04d609b813597ee04d66048135983204d66148135987204d66188135986604d609a827b8cb62b3209bcc7d026f31ec09bccbf026f2fbc09bcbf1026f04dc13dc65d159900561148015802a32f2114ccaf045308fc6584015802a08a609d8229803e08a66558229995a)) (q (ReplayFast.packedGroup 6 0x1766120810c8baf2b2c2ebc5910baf167c2ebcac90bab02e4264437f8e0e0dfe09f870485af104416bc37f05ad174e4c285d18eda1c122e7cacf0b9f1ebc2e7c12d0f511476566851d811614762dd851c8b9b284457345cb88da2b3a2e4c1e3044d171e06382208b8b0a9417145c3930a170e4c684a08af306142bc42ab854a0aae15585c395ce170e56885c394222a822e0c7050b831c3c2e0c9730b7b050c11345b9946a1c122dac3a10e1d16ce32484108b632b9c2d7c50915a50b1e1638ace8a670e3c299c533154916b609684108b5704bc2d5c133082116a635a85a98b6e1d022d3c1630b4b02ec08345a3807a08822d0c6430b431924111459d8ede1eca2b7c56f1591166e158859b904a2b422cccad10b33089c2ccc3a10b331e143ee43338d720cce359841a86570cac199c33315d1165e0508597816e052a188c09d062302a40a5416982d20c463448acc85bf1ec456742938e321d22136c68504db1a2416d42298256088209ac1f7026b080c09acad1026b284407bc3a10fb903c66318c6a802b005400fc0f1003f2b2c00fc229003f040c00fc0c5003f09f400fc273003f03cc00fc135003f0a4c00fc029003f2f3400fcbc7003f007c07bcccd01ef32fc07bc30b01ef03dc6234229845209b609b826d98c631aa114c01f0453333c114c31d04533334114c27b194500a6014822984da08a616c8229971e08a65c6822985be08a65cf822995ee2e8200fc229003f007c188c30f062331f4188cc7b06230c442cbcc950b2f2c9c64b45959ada16563b38d6a8b1f163c2cacad30b2b16542cbcad50b2f37f42cbc2ab1bf5163e2c7859795ce165e6fe8597904237ea2cacdfd0b2b0b146fd458f9bfa163e15b8dfa8b1b3b342c6c24f1d9d162e797858b800e3cc22c4cf450b1310e47a145879e9a161e0048f4e8b033e842c0cfa30b0316042c2ca5b15a516067d1858189de3e822bfcf810aff27d47c1457d83ee08da2bdc9890a2915e60ff82328233105c1bd4105823204160828aea8aef150c5694575871e15d6508836c8adb38cc2b6c83b1c69123606d848d81be2ba2039c48d00e515ae35987048a6b284452240738ec22b52038c07300e301c429ac06d0a69159e3ed8ad08acb2b342b2c08b0acb16ec2b2c1450acb02e456445638ec2138a2b0c0050445082e3ba820b84162b422afcfb71f7115767c5855d871e3e32147c28f15a515165658545817615122a0c54115cd154e06883968aa333ec2a8c6df19f910e621c855193162b6a2a3cadd0a8f22542a3cb7d1125151603284c88a870aa42a1c2a50a870aac2a1cae70a872b442a0ca110a7514f614981348a772a8c57345399c6614e64228e348a6f07dc11d4535959a14d62638535844214d605a81488a5f14bc295429195a60a461008291823a0a42067cacd019f0514067c147019f033c2634531811214c606481448a5f2b74297cb69112d14ae44a8adc8a4f2a7c573451d828a145e0648ac885af194411142c5858a0b5a28ac6b50a2b164438244bb897614562588a7c8a1f2b74287c3550a1f2bfc1ad450d900e1436407850d95a614360fb8ad08717116c1c5c45d07170e2c3a0450b8fba2b4211cc239159d11b635d846c8a0320cc280c16905c91226565848989121406072810889ef2b3c27bc0b106e1131e08e84c7824e08820d0cad303430a2c0d0c041051d06660d0819983320892244cacb09131394244c4c909132c5427b435195ba0d462448351882e0d4606a8350890b2b3c242c1f704710c06438830190f22baa162c2bf058b202456942b7856e0b16162830195aa0b5e4088ad0815f2b2c057c0d7015f02bc08842b595820ad64da8a7684c72b6c131cac904c7210c131c07b04c70b5c131c2b504c70c04131c485098d0676568819d84c20676131819d81be06760ce8ae889ff2b4427fc20b04c513f61a88adc835b06b411244fb876e088223ac47515a113e605784f781860882277ca5309df145c573435386a62b720a6c14d1599137e03a84de89cf2b44273c26109cf1dec273c20b15a5139656584e58212139657c810c84c3098456842c1941a0b02271c6b30e8113861468ad289bf2b7426fc2f706a111960458465811211962328adc89bb2b9c26ecab509bb284426ec80f1545136e175835089af2b9c26bc2af09af13341b644d591d2135646f822289a3260c51f4145828a2b32267cadd099f26a4267c213112d13260838aca898b016c08344c1855e130615284c18562130657384c195a613065288aa289672b9c259ca510967201c259caaf15450c7e18f8ada84bf097c56844ad93b612b64f08226894b18fc252c64715d50e8636883a0893f16b424fc5b315d512762df8497937e1d0224ac8af092b22cc250448f8d12123e34282e0891b07d4246c76105b5122e15482e0890f0dbc25043a983de0ea223ac76f15a511b62fe87a888cb26dc232c7690e810e8e56883a387461f72231c9f308c72aec51f44618bfa118635d87b088ab23fc1dec3bd15b5097612e8ad0855b2acc156445192fe11464b984518e02114611384518e821146106874a889b2b24226caff006700cc564444388863b7a225c4431db911062208f3e8893110c770444788863b8a222c4411e81110e76c844384a23b6a220cf390883094c79d443f881e10fe111843f8ee61ec21e3c721078d) (ReplayFast.packedGroup 6 0x3a7c1b143619d3a0d82308ce9b06c10d7e74b835e86bb3a541ae460f8c1e3932079c0f31c75183e0798e368017388c005460d9c42002a133ce1f04cd182e70e826684b7386c12d46099c32096a12cce1704b1181e70a825884af181c12b42559c22095a079c0f304a9181e0798e12869f37ac1a746019bd20d3a1a5cde7069517ee6f2834a8693378c1a445f99bc20d221a3cddd068d0ca62fc83288627376419440f381e60c4a2fcc0f31bb517de6e1861e8beb370430f45f39b7a18822f8cdb90c4517be6da863a8b2b165431e43099b6218f2079c0f3061116566d980f381e636522c7cd9901e703cc6bf458d81e6360a137cd5704dd162e6ac826e860f355418345899aa60c1a182cd4f06090c0e6a683028b0f352c18142ff8b0e0bfa17dcd4705fd03ce07982fa8b0f3524079c0f31a5d15fe69980f381e634522aecd1901e703cc67f453d9a0603ce0798ce8889703cc676434399960d0a224ccc906850d066638340867f112419f427d99860cfa079c0f304f911260798cc4863b329418e444799460c7218ccca10631111664f8318862f111418b427399360c5a079c27301e5111664e827384e631fa081c273190503c608180f086170c2c078427398ca09ce1398c4a805300a429e43659f7a0d92221cfbf06c90b665c682d884d309a42f7426b84d61572134c2690be109ae135857e888311042fb443b8876161a220c4410bf110ee21d85888883110c222443b88761102221cf2d0bf510ee795858a884b10943004435886a181a1f2c3e50c550d661ac8628884b111c2124435889210d21f2c44307c90d661ac843a888f111c777444988923bb2221c4431dd50d661ac8ee8888f165422344498b1e1122221c58d08850d661ac844a8b2b3b2c304458f9d92182a2c6cec70b190d66762862c84ab383c12a434f8c2217ca1a5c6130c190d2630c860e868f18d431843298c6e163a189c62f0627375c31943099b5e18e2137c26f0be90c1e1ac8624860b0d3c31343038696190217fc3490c890bee2ca82fb9a8a0d1a13eccc1065103ce64c8312818b03cc062427384e60c22079c0f304f909ce17d830681e703cc13942fb860a0bee60282fb86060bee5e582fe85b30bec16cc2d91745161627785848d27176c56d45978b3e165e05f84c88a031404171435189220d4221fc43f159d0f8e03283e28ab71b242ad44518df611422b2c5bf0ac9154e12785528a3b16fc28e45798afa2b3a155c2a90555138e2bc8ace88db11b4567446183ea138a1fbc461159d0e961fb8ad487070e9456741578d260e0a082c15702090c461888acc8a67165c566444d94a614ca11bc237159d098e06a8262879f122c56a4037889a00da115c3cf15cd01f6115807c889f0024227428b85162b4a2a6c54d15cd1b663fe8ad28d9f1fd456946bd8fee2b4a1abc35715b90c861908ada8d5f2a7457346ad8fae2b42353c7fb15a51a963ea8ad08d471f7c56846a18fba2b4234fc7d915a11a763d78ace8d371eb4567466d8cda2b3234cc93515bd1a5e002890c8d2b224c56e468f84921a9a09dc0d9027508fe12888dc82b308fc0ac454f8a9e2b9a144c28915a5152e2a58ae68aab1554573468d90de2b6a11ec00712a904360868aca846b08d4567423384662b3a04bc23d012d0b7616e8ad485c70b8c56a468b85b62b52170c2e115a915ce2b98ac88ae315c45644147828e2b32084c1091595043e0878aca8217042c565411182222b2a344c7a9159d05260a48acc8297052c566435586aa2b721cbc24f072d0d6e1ad8adc806b00d4564402f805e2b22340c86915b519fe4338ada8c9f0844327467d83fa19f63c18ad08cf32b4c33cc1430cf305443fd45938e1e164e2c984c88ceb09b456f467386de2b6a033c067159519c64488adc820f2b2c083c0c1020f0164083466f915e27b21c0c4ef07030e0456946679302199e4ba82268cc3035c330c0e50441197e12788ce8cb72b6c32dc3b90cb30dbc32cc0590539195e1528657855e195e569865794a22b9a329c2a50ca70abc329cad30ca70a64573464f83c616f2326c3a10e19090e0b68aca83d3090c0f446478e42191e4d6874c805300a45e645958b2a35ba322c5951ae119062ca8d728c7b37146e4463b9b8a372a31ccdc51b8d18de6f68df08c6b37b46f946339bda37ba2c7c58f1c0118c62c78e028c5f163c6ff458d8b1a3b4a316c58d1da118ae77e8f008c533bf477f458b8b163cd22c4c5891e91161e2c38f528aff15fc7c3455d8aba3e42313c5951ae918962ca8d768c4737146e646219b8a373a30fcdc51ba118666f68df48c2737b46fb46119bda37e2307c58f1c0918362c78e068c17163476a46098b1a3b5a303cefd1e05180677e8f048bf7162c79b45f98b123d2a2fbc5871ea917d62ca8d788be7163c70445818b023ea200fc01f19e917c62bf8f888bdf15747c94015802a34422f3c7690bcf1dac25045e58e52179638e822689070604241c1890449023e565808f8136023e047810c87c701641f1c06907c70f8c56444818902120e24182248ab721042adc9b112a915662ad85598ab22baa2f1c0650bc7019c433428d898e0a322f0c3670bc312c451f45df959a177e1ec85df824e0522118cacf046308c42efc4090bbf0d9c51f45dd8d762b222edc8f515bd176656585d9959e176614a85d98176))) (q (q (ReplayFast.packedGroup 6 0x1eae4d587ab844e1eae1d087ab82aa1a823d4c3c70d791e8656587a195aa1e8656687a182c61e8605d87a1828a1e8604587a18d161e863b387a18f421ea615787a9856e1ea615487a995a21ea656987a98f461ea656487a981121ea656e87a9937e1ea631b87a994fe1ea63a287a98e821ea63f587a98d6e1ea61c287a987421e9e50b86a08f471ad43d1c7410f471d2c3d1c9ab0f4726ec3d1c7190f4717043d1c4510f211e8604587a195961e8605d87a182c61e8657387a18b361e863cc87a195a21e8650887a1948e1e8652287a193121e8622a87a195b61e8608687a189921e8608387a195be1e8602d87a195921e861cd87a18d6a1e8608d87a18c2a1e862b987a1827a159a3ceca0d14911e6632b8a7c8f2f262456d47958b362b9a3c9c61d0f271584110479187421c9a19ace7b066b0cd473c478f876a0c9233fc8430cfd17a62f4878f8bfe088a3c5cad30f1716843c5c78b04451d7e56e875f8ea21d7e3af878f96820d4a3c5c78b0db10e1e56583878e4e0e1e383838795920e1e02d83868f1b195c3c6c7370f1b1d4c14d478995ce1e26568878994221e265228789948e1e261cd878992521e264b9878992fe1e263c483c88ec72b9c3b1c59b0ec7195c3b1c2a50ec71cdc3b1cad30ec727c43b1c6430ec719b43b1c7530ec702fc14d464395ce190e32187638ec616823c4ca4d0b311df63b18222861b3954186ce6d061b3a2c186c613061b3afc186c629061b187c186cf21061b0f94186cebd061b1844186ce85061b3a1c186ce7b061b39e4186ce69061b0cd4186ce4f061b0884186ce47061b0c347224773907219c23b1c1ad0ec7283c1e4475f95ba1d7e1aa875f89fa1d7e17387508247048c330475b84421d6e330875b83f60982371c6e30e151d665288a7c8eaf23843abc8eb0b411d560fe875583ee1b3a3a9c1fd0ea707dc208475181be1d4606d875186561982240cf63090312047b0474f8bfa2b221cec78907391cde32b8a7c8e672b9c399c2a915a511c605c84718bba1a22234c47108d311a4112473195961cc60868731960a0442397cacb0e5f0394397c3ad02191cb61528ad28e57081c2a047278e1a1c9e5b087068e4b161c6c2471d8d5a1c7609986a08e3738cc38dc2ed1c691c5e523871787361c5e4bf871392e61662096cacf025b1dc4096c6ab0d39046e096811a8e070304564411b8236159a1aec43906bb0d742e145ab95ce16ae56885ab95a616ae52885ab879216ae0d685ab8f0216ae2d5856689ff0b3427fc4ff15a51bf656686fd898e052237bc8070def143437bcad30def0afc16546f3882e1bce14b84dc8ddf0ba420a46eb83de0b920d8c7410363102c0d8c97f036306c451f432585ce0e5a046c325011b023418f454d95ce153615b854c8dd334b4374c5e51a551b9e56d86e786de0c7a31ecd7b0c7b082c6be43a79cf60e9e73c83a78c7a0e9e4398aea834733f40d1c1a319f506b648a83a6834f069c0d644ad849212b236fc0e1044915fe3a4857f852615fa322c9f90c8b25fc51f464192e61906520864183ce1c32094cc7d025304a463d463d9cf618f643e8e7889b7136c56e463b959e18ee35a863b8d7218ee564863b819208ca31cca110acd079637e81e583ca0e1231bc9ad0c6f1c843a2463192e218c231ac1f9047518ce4b986338e1a18ce0f38a428c6325f4113462f88960b3a316ca370cfd18ae0aa822683cb079434046258a3a2b7224bc5bb092d171611385c58eee171638c86a683b728fc0edc1db148916c64df8a828b2b026c132458f942e089a2c6ca0d0b1b25c4520457f8e42089a29ece590a7b395429ec6270a7915765068a4a8a7b39c429ece6d0a7b3a2429ece850a7b184c29ec6110a7b3afc29ecebd0a7b18a429ec3e50a7b3c8430f444b9002112e40785b086ef2b9c1bbc80715a503ae075822486bb125419fc37715b50ca61ae8eb8862f399473e43139c72392a12cce391ca104de09b825884ab0c4c12a43099b2e0c2217dc2fb1b010bfe68b8d3084fb33ac680427384e609f2079c59501e703cc12bc257026f0ca409bc58f026f163409bc57f026f0bfc09bc55d026f14f409bc44b026f0cfc09bc137062d156e4bc855a826f040c09b40c58b8a2b52014c02901890c2e014830a81e300a4078460f805218922cac0290c1d03ce01480f284af00a412b432980520ca22c7c0290b291636014858e8aff00a42c642ff80520bfa2aec0290afd14f6014855c889700a429e433f8052112a18bc029067d04de0148316820700a408140f181e204da312c0f119090c2e1858624818b03146404625818a321a081c0c5020516062c08fb08c4318847d842699ed209a2220c4411ebd187e30f8f5e884b10943124629884a3c52143ce8f050d186674786188c4f3a3430c460d9cba39d2300ce5d1ced002e0058e428bef1834721434f8bee0d3a2fac5f50c01188e6c68da68b17363c6d4426f9a8209ba223cd410b15005600a8d28863b0054693430f861e0c7209bc137088d03160628c6685b32e8416c443b88763d7221ac4350c45189621a8f1687cb10d4788435987ca0d62311c3e51e250d661ac8f0e818b031462640f1818a03c22c0cf9f0b0118867ce858084d33dd4134426b9ee209aa220cf270881187e7928440884b3b0c21242879d4a0a1a30ccea3050d0d8e75083628c27) (ReplayFast.packedGroup 6 0x29341cdc71707370e841cdc29b073708e41cdc6a107371c741cdc0c107370e6c360cac90d830ab4360c6c10e2725cc389c2270e270554389c5b70e85166653d81338b5604ce565813395aa04ce57381338b3604ce2cc813393de04ce4f8813394d204ce395813395a204ce50881338e2604ce1d08133879204ce35681338d4204ce099878d835a2b7a395cad50e571cac56f44f783f613da395c2a50e572b4c395cae70e57166c395c6430f19166656a859995ce16662cd85998e6e16665688599942216665228599948e16664bf859992e6166638985998b321cae1cd8ade8e272b9c389ca4d0e5516ae38985ab8b562b7a38bca510e2f293438bc13515a516ae56585ab959a16ae05d85ab95aa16ae38b85ab853616ae4f885ab93de16ae0b185ab95ce16ae2cd85ab8fbe16ae56885ab942216ae3f085ab873a16ae0d685ab879216ae52685ab826a16aa1cec39d15a11f8656587e18e621f8608687e195b61f8622a87e193120ab23efcad50fbf195c53d471795be1c5e57387178b361c5e54087178cae1c5e526871795a21c5e50887168fbb19443eec6550fad1e665088a468e272b7c389cacb0e272b34389c0bb0e272b54389cae70e27166c389c9ab0e2726ec389c7130f330a6c3ccc1350f330b043cccad30f3319f42c6471395ce1c4e2cd87138f321c4e568871394221c4e522871387361c4e3898a468e2f1c5c52241a7853e069e00481a68fb72b2c3edc4550fb723ac3edc10d0fb7088c3edc0050cc11f663618ac88faf094411147d583161f560c387d58f021d021bac9bf06eb270c1bacadd06eb0dd420147d38c3a088a2adc0070ab51ef650b8a4684872b54121c2430f7b1ef43e8c1ef0ce91f3e21b84868f9320fc32f47c595961f16032809787f21322031c37300c7018c04b47c381061f0e0438ae88f832b543e0c26d15bd1ef656587bd95aa1ef60f787bd959a1ef60b1868a8f172b2c3c5c3f90a89090e121878a8f6f1ad43dbc70306651e862f287a195a61e860fb828e8f172b2c3c5cad50f1705b4170476781161d02315c7bf0d39090e121862b8f4218ae565862b95aa18ae3c5862b93e218ae4f7862b930a18ae4da862b8eca18ae3b3862b8f6e18ae569862b855218aa3dbcad10f6f206c3dbca7b0f6f29643dbca570f6f05fc3dbc3a10f6d1e8656a87a1936a1e8632b8a7a8f1726d453b424395aa090e565824384861e2e0b682e08f0316dc56442439596090e56a824384861e064f8878193de1e063b387818f421e0656887818c561e0615b878185521e0656987818f061e0653d878194b21e0652b878182fe1e0650b878194321e061e387818f16089a0bfcad102ff0e840bfc6a102ff1ab40bfc78102ff1dfc0bfc22302ff089c0bfc17f0f7725cc520478395a61e0e568878393e21e0e4f7878393e61e0e4fa878393561e0e534878387421e0e3c187bb942e1eee3d687bb878e1eee3bf86a68f072b4c3c1cad10f071a843c1c6ad0f071dfc3c1c7830f771eb43ddc2390f7725cc3ddc6b90f7729043ddc70d0f7705fc3ddc7350f77168435e462b95a218ae4f9862b959e18ae4f8862b93de18ae4fa862b95ce18ae2cd862b942218ae3dd862b94f618ae528862b949a18ae527862b95a618ae1d0862b826a18ae350862b8d5a18ae14d862b847218ae099862b818218ae35c862b844618ae564862b82fe18ae2db862b948218ae3a1862b92e618aa3ddcad10f772b9c3ddca110f7727c43ddc9ef0f7726ac3ddca690f770e843ddc3c90f771a843ddc6ad0f7704cc3ddc1ad15bd1e8656a87a18ca61e8615787a1854a1e8656987a185621e8632b87a193e61e8656787a193e21e863c687a18c862b7a3c6c2b10f1b0a943c6c6570f1b1e343d0c6bd0f4302fc3d0c0bb0f431cec336476795961d9e56a876793e61d9e567876793ea1d9e566876782c61d9e05d876782921d9e0a2876785361d9e199876781161d9e13b876795a61d9e160876795a21d9e34587678ece1e863a087a18f461e864df85d9959217660448adc8b1b2b442c6cad30b1b2b9c2c6ca510b1b28442c6c5410b1b1a9c2c6c64f0d410b064f982c1959e0b0656582c181760b0614d82c195a60b0633e82c182c60b064f782c193ea0b0632b82c185620b0615782c18bb20b0612082c18d4e0b0657382c188aa0b0639882c1878e0b062c68ada84872b2c121c24305830b043d0cad50f4305b417042c18d660b0656a82c182fa0b063d082c195a60b0634e82c1878a0b063bb82c195a20b0632b82c1855e0b0653f82c195ce0b063d682c192e60b02121cad504872b3c121c7a10487090c17047b9948e1ede38687b7942e0e123d7cad50f5f058c15347a195aa1e863d087af84861ebe39b87af8f6e1ebe15b87af85521ebe3d78ad28f6f2b9c3dbc59b0f6f1e2456f47b1931219ce33985c28f5f2b443d7c68b0f5f1d9c3d7c7af0f6310e43d8c9890f6325cc3d8c97f0f632b6c3d8c7b10f6f28bc3dbc3cd0f6f29dc3dbcadd0f6f26ac3dbc9c30f6f1eb43dbc36f0f6f0e143dbc2490f6f12a43dbc1b10f6f105c3dbc08b0f6f0ba427e47b195961ec652287b188aa1eaa3d7cacb0f5f28fc3d7ca470f5f11543d7ca170f5f0e1c3d7c6d10f5f29dc3d6c9ab0f5b26ec11347ab95a21eae08387ab95921eae35a87ab8b6e1eae34587ab8ece1eae2d487ab8e96)) (q (ReplayFast.packedGroup 6 0x15264d58549938615264dd854995ba15261708549886215261b785498b36152632d85498952152656485498a921d8e2db87638fde1d8e40487638ec61eaa256c4ad052d1eae56887ab94221eae4b987aa8ec72b343b148098a922026404880d8f222b42404cacd0ec5200e508880393de292a3ffc67715bd1ff672387fd968a39123fdce330ff70bf471a47f98b4219b2381cacb0e07016c381c5910e071c0c26447f795aa1fd615782e08fe70a9417047f19af61fc633e8d7c8fdf2b3c3f7c9f30b95192e63e864b8c9631ea392c3470e4b34d4392c7250bdd1fb66bd87ed83fa35f2392c7251b351fae78387eb9e1219e61f7867987d60882260c3ab098319e4260c4c10fd7079c11347e38cae1f8e12087e389760dc23f0cc470fc3039c62447df9cf61f7e5a58e788fa72b443e9ca110fa71ab43e9c71d0fa51f460d681de83c7078c3e8cad50fa32b2c3e8c1630fa307bc34547c1959e1f060c3841a87372b741cdc5bb07351c4e7198713908638d226ac97909ab210411e43fb86420fee5a083fa86772b7c19dc1ad0677135434c432f9cf60cbe73c832f86760cbe1978ae88a4f2b2c293c0650e25077e0ef85268b8b171456941df83be0f223dcccfd0f730a7c67d41478d42051e26381468f4b2b543d2c1f50d151e363d28a768f070e845684773820e2b6a399c64d0e670e84395cb6b0e1d1b4e30a813a8d8312e419245c9898e14ea144c1fd0d4d01165698045847601161448045808a17260ec85c986f217922c7c1450b1f2c9c0a7453b829a14ee5858148878b08841e2c20106e10ac63958aca83c72b2c0f1cad503c7058c0f1c58f03c70b840f1cacf03c72b2c0f1c5c903c727cc0f1ca7703c72b3c0f1cad503c705f40f1cad303c727cc0f1c6b303c726ac0f1c69d03c70f140f1c77703c72b440f1c39903c71eb40f1c65703c70ac40f1c2af03c70ea40f1c1e30a77079c29d45c995aa17260b1868a8b1f2b2c2c7c0bb0b1f2b542c7c1630b1f04c42c7c58f0b9327d42e4ca370b930a6c2e4c6c10b931b4c2e4c1f50b931edc2e4c5dd0b931c142e4c05b0b9304442e4c2e10b9327bc2e4c2410b932b442e4c3a10b93172453d472b8b221cae02d872b95b61c4e1dc84c88da72b2c369cad50da7058c34546c195961b0605d86c195aa1b0614d86c193de1b0651b86c193ea1b060b186c18d821b4e17086d383ea1b4e56586d381761b4e0b186d393561b4e3db86d38bba1b4e38286d387421b4e02d86d395a21b4e12081108d832b2c360cad50d83058c345458f9596163e56a858f82c6163e098858f8b1e0b82350c3d70d430f74110458f8b1e29da2e4ca570b932934399458f95aa163e565858f82c6163e345858f937e163e56e858f83ea163e565858f8176163e0b1858f9376163e4d5858f8b1e172656885c9874217262ee85c9887217264c485c992e6172656d85c98cb617261c285c88bbb2b2c2eec3870bbb1c342eec4f30f6d163e4d5858f9596163e32b858f854a163e158858f8b1e177621c85dd931217764b985dd8732177656d85dd8cb617761c285dd8cf217261dc85c98b262b222c7c2af0b1f2b9c2c7c2b10b1f0a942c7c6570b1f26ac2c7c9bb0b1f163c2e4ca0d0b931eb42e4c3850b9319e4386458f8562163e152858f8cae163e525858f8982163e5aa858f870e0eae33c85c882632b54098cacb026305b4098c13105c10ce602d833980b20ce62ee870485af39ec16bc3391cf1090e330810c83671b4c0d9c6e1044d05fe623817f8c2a3122099cad102671984099c26102671364110413195aa04c60998131855e04c615b8131855204c6568813195a604c6098817f959e05fe4f9817f8ede05fe1e2817f94ee05fe53e817f836605fe104817f95a205fe567817f874605fe096858e82632b2c098c13102ff2b540bfc1ef02ff05b43454131848604c60998131875604c64f8813193de04c64fa8131959604c656a8131855204c65698131855e04c65688131856e04c616b81318f6e04c653d813194ae04c652c8131874204c60bf8131942e04c650c8131878e04c61138131844604c63bf81318d1e04c609886a285af2b5416bc13305af0abc16bc24305af0eac16bc9f105af2b2c16bc2a905af0adc16bca6905af1e0c16bcacd05af058c16bc0bb05af0b5c14d43ab95960eae56a83ab87561a860f786a18d161a860b186a18fa22b321d5cad507570aa41d5cad3075729dc1d5c2af07572b441d5c2b707570eac350ca7d0d430824350c9bb0d430e84350c7c10d4307d4350c7b90d4325cc350c7ad0d430f1c350c3850d431dfc350c74b0d43197436c43ab95960eae56a83ab959a0eae1d585ab83ea16ae56585ab959a16ae05d85ab82c616ae4df85ab95ba16ae1eb85ab961616ae0a685ab937616ae4d585ab874216ae3dc85ab931216ae4b985ab95b616ae3d685ab8e6216ae1f185ab8076025a099cad502672b9c099c1330b572b3c2d5c9f30b5705f42d5cad30b57294453e45999b0e367a16bcacd05af26fc16bcadd05af0f5c16bcb0b05af0f7416bc14d05af09dc16bc04105af2b4c16bc22105af19f416bc25105ad0e6e56e839b91561dca099cadf02672b2c099cad5026716ac099c133073729dc1cdc9ef073727d41cdcae707370a641cdcad3073705f41cdc65307372b441cdca110737166c1cdc5990737) (ReplayFast.packedGroup 6 0x4d609a858d87a21636568858d874216363d883ab8ec20eae56583ab8e1a0eae2ee83ab870e0eae35c83ab88aa107a09ac761026b0b9409ac59b026b2b9c09ac3ab026b0a9409ac17d026b04d42c6cad10b1b08ec2c6c3a10b1b1ae42c6c3310b1b19cc38643ab95ce0eae3b083ab8b360eae56983ab87561636528858d94fa163625d858d8536163651b858d8666163633e858d8e1a163609d858c8b370adc3ca454995b615264788ade87571d841d5cae707572b4c1d5c807075729441d5ca7d075727d41d5c29b07570ccc1d5c67d07570eac2a4c6a70a9319041e343ab95ce0eae56983ab94a20eae40383ab95960eae22a83ab946a0eae51583ab89920eae25983ab80b60eae1d5870889cb0f64272c3df0cc113060fc8234890f1d0c243cb750e89113e50b8a4087df1d241f7c74507df1ae41f5c08b005d0f4e56f83d3914e0f4e48d8698877f1cd41dfc3c7077f1c7c1dfc715077f1c2c1dfc6e115d5009656a8025804a0efe0f783bf95aa0efe56583bf82da1a2a012cad5004b2b2c012c16d00490cc6395870c84eb2b9c13ac4cd04eb07e408c41318762042a040cad101030fbc040c3eb0eb501f64bf8802809b10c4243402584ea009656a80258f4a00962a4802585c20096012804d95ce0136154804d95a601363fb804d95a2013653b804d94f6013652b804d8102013656a804d95960136098804d8f4a01362a4804d85c20136012804d95ce0136154804d95a6013613a804d83c60136566804d94f6013652b804d94ee01361e9804d8b520136564804d8fee0136568804d818201363db804d893a0136149804d95ba0136333804d809a01f6382807d876201f61db807d80b601f6088807d93de01f63a4807d8e4601f62bf807d80fa0cc6129833186e20cc620d8331807e0cc60c28331831e0cc61108331844a0cc620b833186620efe229844e84eb1e9413ac54904eb0b8413ac02504eb2b9c13ac7f704eb2b4413ac9ab04eb26ec13ac07d04eb2b3c13acad504eb2b2c13ac13104eb1e9413ac54904eb0b8413ac02504eb2b9c13ac9bb04eb26ac13ac1e304eb1fdc13acad104eb0aa413ac275077f0efc260c7b709e50efe56683bf95a60efe1d083bf856e0efe38683bf8cce0efe4ba83bf8e320efe3bf83bf88160efe32e86d884eb2b5413ac7a504eb152413ac2e104eb009413acae704eb1fdc13ac1e304eb2b4413acacd04eb26ac13ac9bb04eb0e8413ac70304eb09d41dfc385077f25d41c3427595a209d6154827595a609d615b82758e0a09d6333827592ea09d638c82758efe09d620582758cba1b62012c549004b04c4012cad5004b2b2c012c7a5004b009413ac3bf04eb09d4260ca77098329ec260c65309832934260cad109830204260cad50983194c260cad109832b2c260c7a5098329ec260ca4d098329dc260c3d309831edc260c4c109cb2dac272c9810b69130653d84c1949a130653b84c187a6130640184c1959613063db84c18f4a13061d0870c84eb2b5413ac59b04eb152413ac7a504eb26ac13ac9bb04eb09d4260cacf09831acc260c73309832b44260c2a50983195c260c13b09831714260c9750e1909d65658275935609d64dd8275826209d656a8275804a09d62cd82758a9209d63d2827584ea130656884c18e6613063db84f286573964195ce7106573a24195c61306571864195cebf065718a4195c53d0657187c195ce3d06573c84195c60706570f94195c34706573af4195c5ef06571844195cd9b06573a14195cd85065739b4195c5870657394c195cd350657391c195ce450657215c3744275937609d64d58275827609d64c48275959609d632b8275897609d63db870c8277195c09dc2a5098100962a480258262009656a80258f4a0096012813b94ee04ee53d813b8ca604ee1e9813b949a04ee568813b931204ee0268081959e0206500807d8d661cca026cacb009b1c0c026c7b70e0900962a4802595aa00963d28025935600964dd8025804a0136567804d8d660136399804d95a2013639b89f2804b1524012c131004b2b54012cacb004b26fc012c763004b2b24012c4e5004b1e94012c68b004b26ac012c9bb004b07b4012c1f3004b270c012c59b004b1c0c012c0c1004b1324012c7a3004b2b44012c3a1004b009438740439d6e010e1c88eb4804b2b44012c04d004b0304012c043004b2b74012c6b3004b1ae4012c385004b1edc012c23b004b094c012ca1f004b0f4c012c4b7004b12ec012c759004b293c012cad3004b07fc012c203004b09d4012c277004b0894012c6a5004b1854012c13b004b0cac012c44f004b1244012c469004b2ba4012c081004b01f4012c02506ad1e8e39b87a38fc627ca3b1c7a50ec71ad43b1c5910ec71c144c445498262152656585498f4a15260f18549959a152656d8549877215262a4876395ce1d8e3d187638b521d8e53b876395921d8a3d1cad50f470b843d1c2a90f472b4c3d1c7f70f472b443d1c7a50f4726fc3d1cadd0f47196c3d1cac90f4716dc3d14763820e1d8e56789f28a932b2c2a4c1310a932b6c2a4c3b90a931e942a4c1e30a932b342a4c5490ec716a43b1cac90ec7041c3b1cacf0ec71acc3b1c49d0ec72b7432dcadb0cb710c432d454995be152656585498262152656d85498772152656a85498f4a15260f18549959a15264df8549936a)))) (q (q (q (ReplayFast.packedGroup 6 0xa26331828985120eae53e83ab87c20eae29683ab8756171656d85c59312171628a85c58662171638285c59592171636885c58daa17160a185c58bae171604485c589da17162c785c58eaa0b2a262c9bf098b26ec262cacb098b1edc262c45f098b02ec262c4c50b8b067c2e2c6630b8b29f42e2c3e10b8b14b42e2c3ab0b8b2b6c2e2c9890b8b1c142e2ca3f0b8b11542eb43ab87c20eae56583ab8e620eae1b783ab8f1e0eae14883aa8513067c144c59b05130a94144cad305131714144c71905130a241b846638176198e4f9866393e2198e14d866389ee198a262c9ab098b2b2c262c7ad098b0e64262c641098b1c14262c4550989198e0fb866395a6198e0cf86638e32198e20586638eaa198e04586638cc61d0e2c787438a761d0e3ee86a08dcb1ae4372c6b304750dfe06b826083c70dfc0f143ab87c20eae3af83ab8cc20eae04483ab8c521bba1c3c6290e09078e09581e383de078e0fa81e39356078e4dd81e38f5a078e1cc81e3870e078e4fa81e39596078e05d81e383de078e53e81e38b0a078e0f183ab85a60eae1d586e58dca1d0e1d0874383ce1d0e5688743948e1d0e2748743896e1d0e165874384ea1d0e286871686ff1cdc1bfc12b06ff07bc1bfc1f506ff0dfc3a14297852e1d6620b87598de61d662a087598b360a9a1bfc4bd06ff0f841bfc6a906ff09241bfc19f06ff065c1bfc45f06ff2b2c1bfc0bb06ff26fc1bfca6d06ff146c1bfc37f0eb310e43acc9890eb32b6c3acc36f0eb312a43acc2910eb30a5c3acc40b0eb315dc04b474382561d0e4df8743834a1d0e0cb874388be1d0e565874381761d0e0f7874383ea1d0e4fa874394fa1d0e2c2874383c61d0e169874386fe1d0e4c4874395b61d0e398874386de1d0e04b874385221d0e1eb874387ba1d0e330874395a21d0e1d0874387c61d0e264874389e616ae33485aa8523022c148c1450523136c3c040978d52025e0d28097833e025e0cb80979596025e05d80978816025e3a5809795a6025e2f280978b82025e14880978516025e02d8097824e025a1bfc9f506ff2b2c1bfc37f0e87016c3a1c4c90e8711543a1c4f3147d1cde4df8adc8e671324399c1110e670244395c03f04411c0e0a1874a870f12c41c3c367070f2b2c1c3c5e1070f291c1c3c455070f079c1c3411982322b9a377c5110ddf102c569442f831210be21786ee8dc3032420d467381320c82328cac90bbb0bac017453f959614fe3af873088bb31f422ec65118f509fe35e827f82721a9a09ac7850d3d04ae565812b817604ae09a812b825609fe22e827f8a7e09fe258827f85ca09fe293827f95b609fe345827f937e09fe56e827f87c209fe296827f95be09fe33a827f82ae09fe416827f8a7609fe0a2827f959209fe13f85dd8116177656985dd8b1a17764b885dd8562177609d85dd8d6a1c4229fc9b50a7f2b2c29fc12b0a7f04d429fc0bb0a7f117429fcacb0a7f29d429fc9bf0a7f2b7429fc7cf0a7f1b8429fcadb0a7f262451f44ad8492105a160c67d05831dbc11d424f8116053a0fecad303fb0f1c353412b826a04ae345812b959604ae05d812b85ca04ae2cd812b936a04ae4e1812b937604ae4df812b95ba04ae3e7812b95b604ae370812b858204ae219812b894e04ae56f812b8cea04ae29d812b83fa04ae568812b895a04ae154812b88ce04ae237812b8a7e04ae569812b890604ae20e812b94fa04ae52c812b8256093e4c48a4a82572b4c095c9bb0257285c095ca1902571eb4095c3c702570924095c77f02571b64095c41702571944095c12b049f047c127c4b7049f088c127c503049f093c2eec3b1044112b656584ad817612b657384ad895a177650885dd94d217764c48a4a83fb0b940fec59b03fb0f440fec65703fb12ec0fe42c195960b0605d82c1826a0b064da82c1937e0b0656e82c18dc20b064e182c18f9e0b0656d82c193760b0617282c18b360b0634582c18582177656885dd8ce6177615485dd8bba1c0e5348703931228fa370c37d15bd177656985dd9596177653e85dd8536177620e85dd8cfa17760c085dd8312177635385dd882e17761e385dd894e17764b885dd942e17760e385dc8d4b115426446738f9e19ce56d867395ce19ce50886738ce61a9625686a594d21a9652386a596fe2912256cae7095b29f4256c4dd095b1074256c189095919ce2538673887219ce56f867386fa0ab2160c2a50583195c160c2c114f907f657381fd94fa07f64f981fd93e207f614d81fd83fa19ce2bc86738ea619ce353867395a619ce32886738fa20f1a31ac1810c6916364dd858d8816163635887ac81c3120c070c0e1059504ee4dd813b935604ee09d878283fb07f42c6c79f06e104d62c681348c531ad4564458d88ba16362c68629931218a62e1862995b618a61b78629937e2b722c6c9bb0b1b2b2c2c6c2e50b1b01cc2c6c0bb0b1b1634314cad10c5318a4339c5e10ce70ccc339c70d0ce726ac1d0465387c22b72314c0730c532b2c314c4550c530e1c314c9ab07411636565858d80e6163605d858d8b1a18a622a86298bc218a619986298e1a04ee2cd813b935604ea2c6cacb0b1b04342c6c4c90b1b09042c6c05b0b1b163438245dd8992177622a8a408b1b1acc2c6c6b9047504d63458135959604d605d8135878604d64d58135937604d64df813595ba) (ReplayFast.packedGroup 6 0x15be333856f82a20cc2176c2eb05db0bb42b7cac90adf2d942b7428d85f20a322d3c5a7159520760fc881d95ce2076266881d84ea2076053840690372b3c40dc6b3103713fc34e47f18e761bba17ec2fd1591006600c802e8e472b6c391c65b0e470134391cac90e4707d4393461f8e72187e39a870c8b3334b42ccc7231a550d2e2fd834b869616666ea85998be216663f8859887cb3afc1f2c42507cb0f9430f481795762b7a07ec70701fb2dd438440ed91c203b6475822281c30604070c18901c303f4070c0ed01c1204e568881388ce204a40acacf102b061c3494813882e204e0cc881383f20b2a3fccacd0ff317a43fc481182c6004a3fdcacf0ff71b0c3fdc5fd0d1116be3fd85af8b5e2b2230fcf210c3d203634282dc8bab015c2ea416995be05a61578169901205a60b482dc857b2b3c15ec2bd044d19d633a8acc8f3b25c43ce48098d0a2b7a31ecd7b0c7b35f431ec63d10131dec56947718ee21a720eccd2d03b334ac0ecc72303b30764569470b82d232fa15ec389057b1ddc34e41b395a606ce50c81b3942e06ce2d081b3878e1bba089cad302271c2c089c2bd02270efc089c74b02271b3c089c113036706cc57545c591561712401c6b30fb90c0636b83018db60c0618083a08fc73db43f1c42104d11f7e38287df8e921f7e4c087df92ea1f7e10b85bc8fbb07d43eec1ef0e091f4615282e48f6302243d8c5630f6326fc56e46b98cce1c42331c9f50cc712c453b45c588b62b7229ec8010a7b201c29ecad10a7b133457344a3894614f6250853d88b2105a278c3c30941112621c844989e228fa21acacb086b016424443598cc60d6635c853c86571ae4195c66306550c3635c830d8cc60c32137c6b9086903ce35c835880d31714034c06901e5095e2e2825780d2095a00ac01504dd111e00a8446805301a4014430b80d20c2a081c069020503c607884488c1f01a430741378b8a04de0348136884b1ae421244418cc6110213ec5c504f9187e331861e8877198c21d43e58d720f923d5c5c519dd1e962e28cf0803f007c68747a3803e3432370c17d05c11a4e3708ace87570eac349c6b3159d0eee1dd86928f432b343d0c4c70f4314ec3d0cadd0f4326fc1cd4795856e1e565738795901e1e56403879595a21e561c98ad28dbf03bc36f478f878e2b4a3c3c0c115951e160fa87488f072b443c1ca1106d11d8e4108763900e0b723afc0bb02911c7e38f875f8e2a2baa3adc08b0eb716ec3acc65302891d0e1c7874394220dea39bc5070e6f0f6429646af95ce1abe50886ae8cff2b6c33fc5910cfd03b607e80ec8e370dbc56e4713959e1c4e25882388e0717f4381c6bb0f651bbe56986ef8d7a1bbe5bb86ce8cfb0e6c564434385e60d0e41d8ada863b39ec18ec87b1cf10c3e56a830f82c61a2a160c2c1061f1dbc567427b94b229ea101c20304f719f4569427181e209c61a18271889209c613d8444802b007c00ac31d002b344c00ac01504e333ec138cb3119f903c603480f181e209c664b8271992a09c6138830e8dab3a4436ac7df1d251ae677286b99dce1ae647c8ade8cc73d64331c3c31ead007e00f85c599ca171635c8ce680d32f24034c0690b8b2b6c2e2c59f178d01a65e48069959601a60348bc6802b343400a430f8c1e0c3a2d7c71b0b5f1c4c56d45ab8ec21e9228bc9ab0a2f1eb428bc3850e05131635a870488bf009c5744013936a004a1bfc1fb06fd093e377824f816e093a095c36f025704ac56e43ab8d6a0eae28b8332852f38cc14bc2f31c690a360c7841481d70614075419f8742067a144c28d15a5078e20581e38f421d2a0cfc1a7059504ae04484da803b051400ec01d0291025e0fd8264802704ac009c7370027117c009c1e3002726fc009c9bb002726ac009cacb002707bc009c7b7002702ec009c1f50027004c04bc585012f29b404bca69012f009404bc2d3012f0a2404bc19f012f2b4404bc3a1012f0cc404bc70f012f2b6c04bc05b012f0dbc04bc097052f132414bc291052f0ee42d5428993560a2656582898f5a0a261cc82898e0a0a26386828980b60a260f3828989920a2622a8a4a833f2b2c0cfc0bb033f067c144c98905132b6c144c73105130dbc144c72f0513025c144c0d705131a84148419f9596067e382819f8e1a067e02d819f8286067e264819f8222067e3a5819f8122067e06b819f8116067e350819f8cd20512009c12b00272b2c009c1ef0027078c009c7b700271cdc009c45f002702ec009c1f5002707b4009c9ab002726ec009c9bf0027067c009cad100270e84009c70d00270cc4009c70f002710e4009c97300270e64009cadb0027016c009c24900271cc4009c36f00271324009c4a900271154009c09100270ee4009c29700270ba4009c3ff0027004c144c05505130a241d5ca7d075729141d5c3e1075728441d5c52d07570a441d5cae70757102c2d7428995a20a2605d828985360a265148289807e0a263c382898d420a2634f828989fa0a2606e87c2833f04ac0cfc1ef033f07d40cfc9bf033f26ec0cfc9ab033f2b2c0cfc7b7033f117c0cfc0bb033f07b40cfc1f3033f13140cfc19f05130e64144c70505131c34144c05b05130ac4144c13b05131324144c11105132b24144c7af05130edc144c66105132b7c144c3d702ad067e565819f8f6e067e05d819f833e)) (q (ReplayFast.packedGroup 6 0x7d400cc7dd00331c3c00cc15107310046568801195ce0046157801195960046008801983ea00663b0801982da0b72008c019002326d4008c9bf0023270c008c9bb002326ac008cacf00231acc008cad100232b9c008c4cd00230abc008c011008710e4021c43300871c34021c29f0087206c4f94011959e0046359801195a200462668011855e004656e801193e6004640d80118d3a00461638011853e00462738011817e0046008804383de010e1d4856e80232b2c008c0e50023035c008c0db00230044021c04d0087129c021c4a100872b6c021c479008711dc021c37300870cc4021c48d008705a4021c1bf00872b34021c16300871a84021c7c300871324021c14b00870edc091401980322b2a010c4070043029c08c401980320086568802195ce00862668021902e008601080438972010e1db80438a06010e21c80438862010e56d80438b22010e40880438d6a010e3ee867480430064010cad100432b9c010c4cd00430abc010c9b5004326fc010cadd0043270c010c9bb004326ac010c02100871984021c25d00870984021c29f008707ec021c1f900870884021c3b10087010c024cad100930abc024c8310093105c024c44100932b6c024c59100932624024c6b50e110086568802195ce00862668021855e00864da8021935600864dd8021938600864df802195ba008640b80218032008601080498102012635a8049814e01261bd804995be0126568804995ce01262668049855e01260248069903a01a62148069896e01a62818069877601a61dc80698d3201a656d8069892a01a62c8806880932b7c024cad100931334024c2af00930b2c024c26100930a7c024c04901e710a4079c4b701e7140c079c3bb01e70ee4079c0f901e703d4079c69901e72b6c079c2b101e71254034c9890fb901265688049855e01264188049882e01261248049809201a639183988093164407940218d6a0086568802195ce00862668021855e008626b80218b0a008602480218a0e00863fd8021816e0086010806994fa01a625d806980d2040e4188103903a040e0cf8103946e040e07e81038b221c8a079c6670e1101a62668069885201a62818069946e01a61dc806995b601a62c880698fba05a2024cad100932b9c024c4cd00931984024c261009307ec024c1f900930884024c40700930ec4021c429008712dc2814021959a00860b1875e80332b2400ccacb0033030400cc9b5003326fc00ccadd0033196c00cc9c300332b4400ccae700330abc00cc821003320c400cc4cd003326ec00cc9ab0033012400cc1190033101c00cc0a70033042c00cc1310033017c00cc06d003312e400cc2f700330edc00ccadf0033154c00cc50300331a8400cc42300332b3400cc225003303fc00cc019004305b4010c68500431324010c2dd00430084021c49b06ad00664d5801993760066568801995ce00661578019899a00664da8019938600664df801995ba006656480199042006641880199596006632d8019818200660248019880e006608c8019814e006640b80198b0a006608580198262006602f801980da00661db801985ee006625c80198aa600663508019959a006628180198846006611280198a26006656980198c9600666e980198a3e006653e801993e600666c9801985ae006664a80199f56006656f80198e16006678c80198f7200663d180199a260066691801998c600663f080198616006613880198f4a006668480199a3e006669f801983b2006669c8019860e006622380198fda00666c480198b16006600c80439cbe010e0218069884201a622180698abe01a66d680698b5e01a674980699eda01a616c8069820601a618c80699a8601a618280699b0e01a66d280698be601a61a78069868201a63d580699a0a01a668d80699b3e01a61a580699a6a01a62f88069801601a612b80698b0e01a62fc80699b0a01a613380699b3601a672080698bde01a63068069868e01a612d8069826e01a671f80699c7a01a672c80699caa01a612c80699ce201a673680699cd201a674480699d0a01a67408069884a01a630980698c2201a61af806984d201a675f80699d7a01a675d80698b0201a6137806984d601a679080699ece01a621d80699e3e01a60798069865201a618b806980d206164048e0c82632b2c098cad102631984098c25d02630984098c29f026307ec098c0fd02630884098c59f0261042e32d898880932b24024cad100930924024c1f900930614024c6670093067c024c2cb009303f4024c0490217167c01b4019959200665658019818200664108019809a00661dc801985d60066220801980b200660f6801983e6006620b801988ee00660858019830a00662468019803200da220c36f088310c425444258c4e109674484258c26109675f84259d0a109630884259d7a109621284419d0211061af84419d7611061378441888220ce78c8f2090632b44418c4cd106307bc418c433105f204c25343798a1e0de6248837a814b02941bcc0ab09ad076637481d983b20de2415cc4710570364624482386821eaa410c429104312dc14647fb81421fee04e84d68adf2b742b7cacf0adf1acc2b7c69d0adf15bc3fdc70f0ff72b6c3fdc7fb10430ee456547fb95961fee32d87fb80b61fee56487fb89921fee3fd882182c62b3240fc05b0991) (ReplayFast.packedGroup 6 0x16040f1ca3f03c725fc0f1c16503c729140f1c38f03c7076c0f1c4d703c72b440f1c51b03c712fc0f1c26103c7078c3a6c08b0e9b05143a6c3d90ed5160656585818b021d36117874d88aa1d360b2810c8b03135c2c0c4bf0b0308bc2c0c3670b032b2c2c0cad10b0305942c0c6610b0311542c0cadf0b0316043a6cad30e9b1a142ef458191e216062c0874d95b61d363bc874d820e1d36564874d8d761d362f687b289af135c3a6cadb0e9b12c43a6c3670e9b2b7c3a6c8f1080d135e26b874d959a1d363428ade89af135c3a6c51b0e9b12c43a6c21d0e9b12fc3a6c22f0e9b12f43a6c3670e9b1e5c3a6c74d0f47209c3d1c80f0f4720043d1c7950f472b9c3d1cad30f4713843d1c4c70f47024c3d1c2490f4707543d1c7230f471eb43a4474d86ce1d36258874d8e9a1e5e4b987bc8e9b05943a6c22f0e9b135c3a6cacb0e9b2b7c3a6c21d0e9b1d343cbc8f90f2f13243cbc4dd0f2f1d843cbc5e50f2f25fc19c474d82ca1d36258874d845e1d3626b874d843a1d36322874d8bca13763b084dd8cfa137639184dd80261d2226bc16509af146c26bc4b109af087426bc22f09af0d9c26bc7a309af2b3426bcacb09af137426bc45509af076c26bc2bf09af2b9c26bcacb09af137426bc45509af1d8426bc64509af1e5c26bc2cf09af004c26bc6b309af15fc26b44dd9596137608384dd899213762a284dd9592137602d84dd8d7613763b084dd8f2e137616784dd8672137638784dd802613764b984dd92fe13761d084dd8ade13763a684dd878e137632784dd842e137626b84dc8f471a1456f479790021e5e3ca828e8eff291c3bfc7c70e1918e62e2849481b3198406cc0d90c711dae3308aca857f284415fcab514890ade15f82b7856e1dae568876b904a2b9a3b3c6b30bcd1d7e02b84c881e70224079cac901e7022c079c58d01e703cc3afc3c70e891d6e386875b94861d6e0f38674895b10e4256c399095b12b4254472383221c8e359823a8e1705f4172470985a61c2621287098f2a0b3a22ccac314f5034e069845988ae11661e184598e12116622c870b8e161c8e4f98a768e172b0c56f445988b21c2e56e870b8b761c2e564870b8b7e1c2e566870b81a62052384c7610e131d04384c3ab0e132b34384c68515bd0c5e23b83168dff1154086467d8ec20b3a2a7c6b5092d0e4602b839180ca0e4633e8ada867f0e4419f4093882e024e08c80938126153a251c4a30dff105c37fcb4d094d1bde73086f78ffa397a36cc76904e11b565278a7a8d9f2b34367c0bb0d9f0edc37e46cb95a61b2e0cd86cb94ae07f2363c3b9159502d656680b5819e02d635080b587ba02d605a835e8c970594325c8290b67166c17045ad95a616b652c85b280eb028c03acacb00eb16b403ac64b00eb01d426446c185621c12354c3b70e651a1e4228ac88ceb1d2c33ac14307f905960b28aca8c972b2c325c5ad024518ee1e185628747285c1d145678ace2b421bbc50706ef14441bb45678c3a159a107c20f079118e611086398cc218e60748136818f0ed4063c0c70c730f6c192463595a618d61e386358b4218d636c863596f61b3a2b7c5b70add18c60f7868a8c4f085c313c4d70a8115de10b857681b3036409b41238222048e04881228bcf01642f3c7970b59172605783f88b5b015c2cfc05b0e090cae220832a849f028412743bf8e720efa00fc01f1a49162e00f8d2281e303c43d241918d96064656481918322162e3638ace82cb05942c5cacd0b171a1c2c5c16d15a9160647087da828f051c56641e58dfe07922b7c75b159915b640786f6869702ec1a5438d871a2b3a245c48b15a908d611a8ace8abb18d4567406383e2018a1d9c3b30d810ce6032833886eb26d41ba455388b22082224c9f5089114ee21287668a6314ec566451384160a3a26bcad309af0aa426bc509051d126e2c28a80862739a4189ce6b06270c4c73044478a9e111e59d85548887008c57443cb92220f2a220c5af088315b456e443b8d0a2b7a0fac4a103eb179c0fa44258ed607d60fa8ad4880f262451f43bb8b0a29f21bec6a90f590dce5738373856e0db21b1c3cd15b90d866bd8361840635f217ac18905eb130c17ac2f508290d7e56685c881231324048c09102210d2e567834b817e0d2e05c834b8fb21a221a0c38f068313b4522432993ea0ca64f982388627397c189c7fd06250c5e23c8ae885b31f9c3a442c788a60b1e22c82c789060b1e11282c783f208e2138c08b0e8109be13b837a845326ac114c7ad045318c42ae4125824a16b208fc11f045109ae1e3826b8d7a09ae36c826b94ae09ae3bf822684cf0d8c133c3e504cf3af4133c61104cf0d84133c6d51d01096e320857e830b2b3c0c2cacd030b02d40c2425792e60e120c5c1870317062c12bc497159106160c28acc846b07ec11a424d830e09360c8870c830b08040c2c11d030b05340c2c08b030904fe09f824d82861d220dfca57057901ee03d8220830b18ec3a0416982a2089a09bc63915a104c62988acc80bb2b2402ec18700bb022402ec05d02630bac098c0c9005d048e01d8220821707d4085c82d0d15040e56581038cc2040e1fc810881eb0df456540f3811603ce04480f38e8203ce3648ac881032b34040c14501030534040c3df098d01a640b801280931f7c1984043871e010e126869e8033))) (q (q (ReplayFast.packedGroup 6 0x1cb20e9c1d315d1188e177839686c3045c0a6431387421c4210ec36104390a5e14b83128bb71afc411432b86c20cae2ed832a861b176c18642738d7e09ca005c2970015096614b82588bef0a5c2fb42fb86c20bea00ac0150c470d84311474d86c23612396c2971c79007e00f8d3c81e303c46854725803e34fa37bc3611b0d1b261b08d888d630a5c71f4633852e3902317c0f11a11184e4fa861389621a722e3cc7d0b8f04a431943e58c5e2b52058c0b10b8d0ef636483bd8d62089a1acc5db06b339641acce5506b339cc1acce8906b3184c1acc28706b30f941acc359077b3af41dec6f707791c0e1ad870386a61c061b587c28dff059437f46cd83ee1b3656786cd817608ea203c40711e118f60fb82948b2b165416544d191e21342133c5db04cd0d26409837a861703c4185c6bf06170d84185c2970617176c185cd090617347c185cd3906170c14185cd870617367c185c5f106170c2c1a4c4450693208c1a4cd050693346c1a4cd350693161c1a4cd850693366c1a4c5ef06930d2431ec6090c7b38fc31ecad30c7b375431ec1290c7b0d1c31ec0290c7b181c31ec2730c7b38f431ec27d0c7b395431ec2ff0c7b39b431ec2fb0c7b3a2c31ec3090c7b0a1c31ec2550c7b096431ece6904cf3a1c13344e195a6138610084e08b7715fc2ddca570709138656984e1823a13822d7c08b0b5f16ec2d7c0b515b9162e205858b96da1d2207bc0f715a1155e5ab855687f70fec56d4441878e110642a871e802b007c00acd430029007e078801f803e110668484418882162e568858b8b1616be0d18d12888303c4220c01f0883154468443618c7a0d861b08ace852f110414bcadb052f16bc14bc29715b91b1636286cd93f21a222a4c3c30a931f3c2a440f181e21afe0b28cbe8a732b3c29cc6b307050a5e29c8297852e2b22128c2510b411a964d586a594ae29ea32ac6d70cab1d7438743cb9e0e0f2e1e58f088c67195456946119a860c1226aca0109ab1b3426a42fd90860bf20a0c741028305043a245db9d6e176e19f8eb48bab166c2eac6570791095e4d582579376095e1d0825781fa095e12b870e8b9b1f3452245778e0a15de3938577832215de35f85778d7615de1d08577883615de204857793ea10f2282c9f50a0b12c453b44db8322136e3c6841a88eb2b4c23ac1df08eb190c3d4445595be115655d8698864b0ed4192c3dd064907260e4845596ce15fa0e4c74503931d040e4c1c9078d10f653b843d841229f21e7c05b0e09031e25f80c6873f022c1cfc5b7073f0e7c0a243bd9c9e0ef630883bd9cde3a121d1c7f315a90d9e2ed83bc845f2b0c53b422d8baa2b2a10ecad3043b374c10ec5990e4908363af8aca8033059400c41e395a2078e0cd83a2806f0dbc26d4019803200de566803783c600de56a8037845e00de01b820d884a0836106821d85c20876318821d8d660876565821d88aa087656f821d899208765c0821d8ece087602d821d80260876564821d8e0a0876387821d8ade08764b9821d92fe08763a2821d878e0876327821d8aee1702106c037041b0064106c1e3041b12c4106c21d041b08bc106c367041b0834116c425045b1c8c116c633045b0b84116cad5045b1c8c116c425045b08b41e7ca45079f19141e7c505079f2b341e7c40b079f15fc1e7c08b079f2db43ac422d95762b7a106c1e3041b18c456a403783c61a2a00cc1e30033087400cc22f00330d9c00cc165003300dc00cc68b00332b5400ccacb0033115400cc4c90033016c00cc425003308b400cc72300331d9c00ccac900331c0c00cc5a9003315bc00cc20d003108b63188ad4806f059401bc3cf006f2b7401bc1e3006f12c401bc21d006f08b401bc4bf006f08bc01bc367006f01cc01bc723006f00dc21ec7b3087b11d421ecae7087b0ebc21ec2e1087b2b5421ec97f087b25cc21ec073087b173421ecad1087b192c21ec2a5087b2b4c21ec777087b0f1c21ec40b087b0e6421ec65d087b297435e403795aa00de2fe8037959600de56480378bce00de0488037822200de01b843d807a10f6110843d800a10f6207843d8d4a10f6573843d8fea10f6170843d95a210f650c843d8c3a10f2352ca0f0d4b2914352cab315bd173650885cd948a17365598ade88eb2b5423ac48b08eb1fd423a445188a2173638085cc8c8f058c56545cd82aa1d2a2c0c8f115b5141656984d7854a135e15484d78b9a2b421e7c1e3079f2b541e7c165079f18c41e7c1e3079f12c41e7c22f079f0d9c1e7c3cf09af135c57344dd82ca137226bc16509af2b5426bc68b09af0b8426bc6b309af109426bc64b09af16fc26bc74109af1d2c26bc26109af26f426bc5c109af135c282c75b09bb2b2c26ec05b0d49135e4b984d788a2135e20584d78e5a1e0a1e7c165079f2b541e7c7f5079f0f3c26bcad109af2b4c26bc68b09af109426bc6b309af16fc26bc64709af1d0426bc74b09af26f426bc5c109af1c6426bc4510c99078e0f184d7958e2b7a21dcad10877099421dcb3b04bd0e4e282811884c31d04106c20d0e95078e21d81e3959a078e1b381e38962078e2c081e3947e078e4bf81e382ca078e0ed81e389ae078e56881e3843a078e11781e38ec2078e0f182618f2a09861c982618f1e13720f1c22f03c708740f1c72303c71d840f1cacd03c70d9c0f1c4b103c7) (ReplayFast.packedGroup 6 0xbbe1cf82ef94f60bbe1eb82ef8fce0bbe10b82ef95a60bbe2e082ef830a0bbe31e82ef8b5e0bbe02d82ef87f20bbe56882ef863a0bbe21c8790828f27cc344413595b604d6044813582ae04d61ee813586de04d61758135828e04d604c83268007382c001cdab0007350c001cad100071544001c62f0007347c001c72500071624001c6c90007368c001c5f3000717ec001c60b000718cc001c12900072b2c001cac900072b6c001c059000727bc001c9f1000727d4001cad500071004001cc970007318c001c0c9000710e4001c973000728a4001c2f900071ba4001cadd00073a44001c45900070954001c3cb0007000c09ac2ef026b0ed409ac3ef026b043c09ac217026b185409ac3a1026b04d41cc430995960c2626483098f6e0c261fc83098e820c2609383098116053217fc40105ff0b3c17fce0b05ff2b5417fc8f105ff262417fc0cd05ff2b4c17fc33304b50bee1de857e84fb0fb456d42738af609ce12d82738c8209ce0548ada84b32b2c12cc36704b323c43b94255803e09562c482558d9209566d18255802a09562f98255869e09562fb82558c5e09563078255888a09562ed82559a0a095669082559a72095618282558dee09566cf82558be209562fc82558c12095635882559cb2095630082559a36095669a82558b0e09563a682559b3609562f78255868e095630382558e5a095672a825586b20956739825584b2095612a8273861209ce17d827385fe09ce13e827384e60e9e01483a7988e0e9e62483a78c2e0e9e30d83a68b8f12042e3c3cd15b9017e565805f80be171a308cad50c231d8416745dd949a0e82267c705099f1c3c267c1dd0a2d0fee4c483fb91e2292a1f5c63d159d0d8656a83618eda0e221a6c0f5069b13742dc432188720c8602d831d87f6043a183ca7d060f29ec183c9f3060f004c567417f98c605fe565817f80be05fe397817f800605fe6d5817e82b7056c1b0407b80f60be2181c3010a5d01ee298807b823a01ee565807b95b601ee1fc807b86de01ee087807b864201ee373807b813201ea17ccadb05f32b2c17cc36f05f30c9417cc35f05f30eb417cc673021d03366c980cd802a033656580cd8c7a03366d580cd95a2033640080cd9baa03362fa80cd8bee033609480cd8c1e033664b80cd888a03362ed80cd81e203362a880cd9a0a033669080cd8e4a033668980cd9a36033669d80cd860e033636480cd8c22033637b80cd9b4a03362f980cd8bf6033630580cd8c6603366cf80cd8be203362fc80cd8c12033635880cd9cb2033630080cd98c6033652080cd889e03363e580cd8f8e033637480cd9892033638680cd8e4e033638380cd9a6a033601480cd8322033656480cd80b6033613980cd8466033627180cd84fa033610080cd85fe033618180cd8e9a03366cd80cd8bde03361a380cd8c0e033639680cd870a03361be80cd819a0be61aa82f995ba0be674882f988b20be618e82f984260be61ac82f99e120be600182f992560be617782f987d614aa066c191019b2b6c066ce5f019b033417ccadd05f3116417cc8ab05f3133c17cc21705f320ec1f740cd9cb2033672a80cd9ce6033656480cd82ae033604480cd87ba033601780cd869a033617c80cc86ab1c341aac72706ab1c1c1aac19106ab2b241aac05b06ab022432842478d56091e34e82478992091e0a883e283a3091c0e842e78d6a1c1205bc311016f14cc1b640b380b21772054c0d701530f0c054c9bf01532b74054c6a101530dbc054c0f30153052c054c4fd01530d54054c2e7015302cc330409d813a02a61b680a9816e02a60508148813b0274054c0a902910dfe1bf8ad08b8f0ec4121445d88ba171a24dca5115050cbe56a832f95960cbe012832f9022126a185cadd06173a4c185c32f06b105fe0bf830a89030a8c1af40cd9d26033630c80cd8902033613480cd95ba03363f580cc8adb11142ed454b92e2113a1f6c8af07db19bc1f6c1e1066b1a3419acb630d01066619a835881df15b4077c0ef033106d657381b5832206d656581b58e8206d613881b58b5e06d603181b5812206d604781b5836a0fb60e183ed80a20fb62a583ed83d20fb61f68ae8861b2b74186c9bf07350336066830d861a08921fdc09907f505fe623817f989205fe074817e8e571cac1444793941e29023c7cacb0f1f1cc43c7c0d70f891e36478878d931228fa3c1c25d0f072cdc12f4777937e11623b8c0f5147d1d6e565875b80a21d6e06f81108b0310e42c0c4370b031604159403b8e6200ee01d87c488ff143423fc20b0d3911f623e847f88fe1f0a380c3c10e0312a4380c1eb0e01162e1d8858b876e131a289cacb0a270834289c0570a270edc0914497894e125e1e1822e88f311e424bc4770f8505fe623817f989205fe0bf849790561e4a001c7eb0007000c1e543138cce0c4a209c761092d1036139827c8487090c56542d785ee1032143c51315a504ae0958adc819b3a4c066cadd019b0334143c2d7050f1204143438995aa0e265578412852f0f1c2c5428786b209a2133c22704cf0e243b8425984b2099e7378267852e099e7458267850e099a2e3cc7b0b8f1d6c2e3c5c70fad1dae52c85b0865717e4195c32b0ebf1824358475d95760f323adcc7d0eb7047c63d41d79a5a075e69581d383ae074a3acc0a90eb302dc1b946bf8c0e)) (q (ReplayFast.packedGroup 6 0x9ce5648273871e09ce271827384e60a561548295860e0a5620f82958b0a0a560c7811884e702cc139c76104e7182c139c7c704e70cc4139c37d04e72b3c139cacb04e702ec139cf6d04e71084139c26904e71d84139cf1905fd04c615482e480f72b3c03dc76100f702cc03dc40700f70f3403dca4500f728fc03dcadb00f72b7403dc38f00f710e403dc13100f7059403dc70900f71a1403dcacb00f702ec03dc09d00f701ec139c05b04e7095c53b407b959601ee05d807a82630f34098cadd02630dbc098c439026313c453b4047959e011e13980478ec2011e0b280479596011e05d8047808e04c2139cad304e72b3c139c1f704e71d84139cacb04e702ec139c2d504e70a6c13940b38ec202ca13ac46904eb2ba413ac47308d502ce56780b3816609d605d8aca80db0884036c7eb00d9096e27d8502833702240cdc0f303372b240cdc97303371ad436040b382ca02ce0cd80b3959e02ce56880b38166096e12d8275802609d614c827595ce09d61578275852a09d61b88275883609d619982758e9209d6390827594f609d62c2827584ea0d1e0038347831e0d1e1a385c0852b27d453b425b82ca096e059825b95a2096e0cd825b9596096e12d829593ea0a561b88295852a0ece12083b382220ece02d8630852b2b4414ac41b052b2b3c14ac371052b0a8c14acacb052b0a541d9cadd07671ddc1d9c54f076716141d9ca5107672b241d9c18f04e9096e0b2825b959e096e059825b95a2096e0cd825b8546096e565825b879a096e56e825b84b60ece14a83b3858a182a14ac2cf052b2b4414ac4f7052b1a8414acacf052b201c14ac685052b055c14ac29507672b241d9c3b309b315ec56d425b879a096e56e825b82ca096e567825b8166096e568825b8336096e25c825a852b2b4414acae7052b133414ac37f052b0274110425b89d2096e279825b8802096e305825b8712096e121825b8eb214c20cdcacf03372b440cdc0b303372b4c0cdc1f703370dc40cdc9f5033712e40cdc3cd03372b740cdc16503371a1424040b395a202ce31980b382ca02ce0988046815302cc564404793de011e4fa8047959e011e20d80478322011e5658047808e02a600980a9839202a63a480a984b602a60cd80a98b8202a647c881e808f27d4023c41b008f2b3c023c9ef008f0644023cacb008f0a54023c047015313dc054c34d01531904054c25b01530a5c054c40b015302a426ccadd09b3022c26ccac909b3063c26c4131880e04c61e6813195b604c656e8131959604c639781318e6204c606b81318d4204c65678131879a04c656e8131826219460098a7682631004098c145026304c4328c0f30ca32b24328c1db0ca325cc328c6b50c7b1374382463395a218ce567863395a618ce0fb863382ca18ce14d8273959e09ce0fb8273880e09ce1e6827395b609ce56e82738c6609ce20082738e5e09ce2988273816a09ce3918273811209ce138827384e62b22319cacf0c67004c53b463193ea18c620d8631832218c63828a3689b32b2c26cc40109b30e2426cc2cf09b314c426cc14509b32b9c26cc0a309b30f7426cc6a109b3105c26cc66109b31364318c54d0c6301fc0864589930a1dc200fc01f0b1118be392858881e303c469045db8c5e347a2c4c5890d910c1618286f686330c642ed411f959a047e08f81488c372dcc3c6448189022b3230cc70315b908a6554822881c3203c070434d82ca0d32163c2c7159d0fbe18e83ee88a31bec228409381262b9a30bc3b10d9d042e0b2810a8bdf17bc56a43bd877a2b3a29bc537159d0b9e0b282e682b7056c56640cf82ca033a2d7c5b70b5d175615785d48aaf1b1456741e38aae0dea0c9c19303c5182e33e8ad48c131fd456a4195832a1b2a26ac63115a901f6554807c82c31e0c568406382c2018a223c9af09a90c962238ae6817b02f419246078c622b5227bc4f7159d1806573860195a2180640787888bdf200416745878d9a2b3a235c46b04490c0e56e830386061c9a107c1ad041d116656784598a1a0a52222c2170741083e573820f9422083e10786ae87e328343dd43ed8c1618ca1e5c33f063d07264fa81c983920f2e2bf83cb95920f2e0c88692819303241e5c1870a6d0dde0fb81038e92040e2bf837681df2b3c077c6b30d1102b603580ad959602b603280ad8f1e02b6056810281c30624070c18101c31434070cad101c30b14070c0e101df0a3c077c6df01dd0ef60c083bd83fe08ea1d3c8e90f9106660b281998d0a066639786fc80db2b74036ce93033101ae565806b80d601b603683a7817a1f121bbc5e5051d0c8606b8320810f0644043c56f0e81018e043806286b30fc456a434785622b22067c08b019f19a40674321858a0c86110832186ee0a2218ec745063b2d9c3a442e78d8e041a139c75d04e72b74139cacb04e702ec139c40104e70b54139c2cf04e715ec139c6b504e72b6c139c0a904e72b4c139c11d04e7049c139c3f904e709cc173c5af05cf133c173c05b099109ce56d8273959609ce397827395a209ce12b827386421dfa054c57b01532b6c054c6b5015326ec054cacb015302ec054c40101530b54054c3a501532b44054c72f01531cc4054c273015302a4173c4dd05cf25cc17342ef95960bbe05d82ef8af60bbe35a82ef8a9e0bbe56d82ef8e920bbe3a082ef95ba) (ReplayFast.packedGroup 6 0x2b24028c18900a30c34028c3c100a3018c028c53100a30484028c11700a3162c028c27500a30144264408595960216567808593ea021625c8085810a033633180cd819a03a62e380e995ce03a603780e9876203a640780e9821a03a650880e991e203a611480e981d204d6356813582a2036206ec16501b904a6142809281bb2b5406ec42501bb2b2c06ecacf01bb0ef406ec52701bb2b6c06ec2cf01bb0adc06ec80f01bb1a1406ec0dd02531f04094c38d02532b24094c1c302530c34094c4c90253162c29840dd896e037625d80dd819a03762c28092819b27d4066c4b9019b0f34066c35f15b901ee565807b82c601ee293807b95b601ee567807b83de01ee0b1807b85ca01ee345807b902201ee03d80cd959202f656780bd8d0a02f633180bd846e02f613b80bd8a620e6a042c9f5010b12dc042c417092d01ee567807b8cc61f02001cacf0007000c03dc0bb1595014e5658053804a014e19780538f5e014e13c829a808f25cc227402f92fe00be4f78a3e80072b2c001c003005f2b4c017cacf005f1ebc017c025005f09e4017c371005f27d4197400f8ec2003e0b2800f8d0a003e565800f8b16003e298800f829a003e56e800f8116003e1e6800f937e003e3a0800f93ea0cca005cad300170a2c005c093098d000e68980038166000e2a880038bb6000e56980038252000e3078003959e000e6ea80039f56000e1b280039b26000e00a80038006002e478800b91d6002e47c800b9596002e56d800b9cc2002e05d800b80f6002e7ca800b808e002e6d5800b9a86002e2fa800b8ec2002e16a800b8c5e002e6d1800b8be6002e2fd800b8016003e066800f95ce003e2af800f8c42003e3f1800f84e6003e705800f8c16003e200800f87da003e405800f992e003e494800f8c1a003e2b6800f9e12003e78c800f9a0a003e68d800f9a76003e182800f9b3e003e2f8800f8bf2003e3af800f9cb2003e738800f85de003e4fa800f946a003e4f7800f9456003e007802f95ba00be1aa802f8a6200be05e802f8dba00be263802f8dd205fa007c691001f325c007cdd5001f36ac007cd93001f344c007c551001f176c007cd43001f18bc007cda3001f17cc007c5fb001f0fb4007c761001f2b3c007cacb001f02ec007cadb001f318c007cad3001f04a4007c54f001f26fc007cac9001f0614007c4e3001f0164007c10f001f04d4007ce91001f0954007c6e9001f0764007c6dd001f10ac007c18f001f0bc4007c233001f00bc007c033001f0c8c007c31f001f080c007c085001f003c029c05301bb1a7c06ec0dd03ad0bbe56782ef95960bbe05d82ef94ee0bbe12b82ef80b6132214ac761052b23c414acadb052b23e414ac107052b137414acac9052b095c14ac6b5052b16e411742738ec209ce5658273817609ce478827395b609ce47c8273902209ce2648273820e09ce02d8273959209ce35a82738b7229da066cacb019b02ec066c8eb019b203c066c3f5019b2044066c6ff019b1b54066c22f019b29ec066c7d3019b27bc2ee407b816601ee569807b8ec201ea001c7610007000c066c0b3019b2b4c03dcacf00f72b2c03dc0bb00f701ec066cacb019b1a14066c165019b0f34066cadd019b14c4066c58b019b1324066c05b019b095c53b407b93ea01ee4f7807b946e01ee199807b8e1a01ee368807b8dba01ee1d0807b8f5a01ee3a4807b842e29ea001c0b300072b3c001c04700071d84001c00300f7284403dc3f500f70ab403dc2bf00f7203c03dc98900f727c403dcacb00f72b6c03dc16300f702ec03dc81100f71cc403dc6d500f70a6c03dc39d00f7080c03dc5670445000e14a800395a6000e1398003959e000e56580038176000e34880038d0a000e0b280039eda000e7d580039f2a000e1b280038abe000e310800395ce000e210800384d2000e03d800393de000e4fa80038ec2000e02380038166000e06680038872000e514800392e6000e177800394f6000e00182f990520be614d82f986660be610182f98f0a0be610b80f680072b3c001cad300071d84001c9f5000710e4001c97300070bbc001c60b0007202c00142ef95b60bbe56582ef81760bbe3d682ef937e0bbe36882ef87c60bbe17c8adc8007182c001cacf000727bc001c9f50007344c001cad300073754001cd9300070bbc001cf190005033613980cd95b6033656780cd9596033605d80cd8d0a03360b280cd80f603364fa80cd8ec2033606682ff90220bfe0c282ff86660bfe1e78308852b2b4c14ac273052b1a4414ac685052b059414acf6d052b3eac14acf95052b0d9414ac55f052b188414acae7052b108414ac269052b01ec14ac761052b011c14ac0b3052b04c414ac60b052b202c14ac0cd052b2b6c14ac439052b0a5417fc4f105ff26fc38d4295959e0a56569829582620a56305829593de0a564fa82959a260a566ea82959b260a5617782959e32000a066c60b019b382c066cacf019b2b2c066c0bb019b1a14066cf6d019b3eac066cf95019b0d94066c55f019b1884066cae7019b1084066c269019b01ec066c9ef019b27c4066c9f5019b1d84066cf19019909ce5678273959609ce05d827382ca09ce03d827393de09ce4f8827393ea09ce7d582739f2a09ce1b282738abe09ce310827395ce09ce3b08273816609ce4c482738a2a09ce2a582739482))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e00780b280872b3c021cad50087010c03cc1650025010e007804395a2010e0b2804395aa010e15380438cae29ea007c00f00871d84021c00f00871094021c1650d15003e001800f959e003e021800f9002003e565800f8176003e167800f82ca003e009800f8d0a003e03c800f8e82003e149800f8e92003e045800f8e42003e0a6800f828a003e53b800f801e01ee564807b85ce01ee03a807b8cce2b6a03cc5050755003e158800f801e15da021cacf00872b54021c04300f3004c03cc1631595010e01280438b0a29ea007c1ab0b69000e001800f936a003e007804395a2010e56980439596010e062804387d6010e4fa822e801f000c007c9b5001f2b4c007cacf001f2b2c007c0bb001f010c007c003001f1db4007c07b001f2b4c007cacf001f003c03ccacb00f302ec03cc04300f30ef403cc079016b059405ac685016b03d405ac2ad016b28fc05aca41016b107c05acae7016b0a6c05ac38f016b062405ac085016b2b7405ac417016b29ec05ac531016b1614137407b800601ee007807b959e01ee565807b817601ee0b2807b8a4e01ee56d807b95a601ee021807b8d0a01ee03d80b5877a02d605e80b5859e02d615b80b5901e02d615a80b593ea02d640a80b5871a02d611b80b5959202d60c880b5861a02d636c80b58a6202d609480b4817b2b4c05ecacf017b003c05ecacb017b02ec05ec043017b000c05ec165017b149c05ecadb017b20a405ec1ef017b140405ec2b5017b27d405ec815017b02f456440c5959e031656580c58176010a03cc0031309003e001800f959e003e569800f818a003e0078079930a01e6066807980f2033e56880cf83ee033e56580cf8176033e2c380cf8536033e0c880cf947e033e26e85d280f32b3c03cc0c500f3000c03cc0cd00f31db403ccacb00f302ec03c40cd95aa03363458646801f2b2c007c0cd001f016c007cad3001f2b3c007c0bb001f010c007c2d5001f003c26440cd95a6033656780cd9596033605d80cd8086033600180cd819a033e00180cf936a033e4fa8a76819b106c066c1910ba503260b182e4818b2b3c062c0c5019302ec56540c5959e031656980c5818a032656880c983ee03261b880c993ea032600180c9936a29da062cacf018b0314064c0bb1595031656780c5800603162128079930a01e64da807994ee01e64fa807993de01e653d807989b601e63868079888a1d22021cacb00872b3c021cad500870094021c163008713bc021c01300870a9c021c27900870dc4021c9f51501000e56780038006010e05d8aca8007000c021cad30087010c03ccad100f315e403cc9f500f301e4062c3cd018b2b74062c0c50193152453b40c5819a031600180c595a6031602180c595a2031656780c58af203164fa80c5879a031656e80c59596031603180c58a6e03160c480c58302031606480c583ee031606280cf8872033e21b80cf884e033e0db80cf9492033e13180cf844a033e1c780cf88a6033e16580cf82c2033e15d80cf8572033e06f80cf81ca033e06b80cf8d42033e30c80cf865a033e19b848c818b2b4c062c043018b2b44062c079018b2b2c062c0cf018b000c062cacf018b15e4062c9f5018b031406ec3cd01bb2b7406ec53701bb060406ec18901bb128c06ec49701bb2b9c06ec0e10c15033e0b187d0819b2b4c066c043019b2b44066c079019b2b3c066c579019b12e4066c0c5019b27d4066c809019b05942e34079800601e65698079808601e65688079838a14da029cad300a72b3c029c1f700a71324029c09100a701e4029c4c700a716bc029c0450e9501460b181308087000c021c04300a3059407a4043959e010e569804380a2010e00180438086014e02980cd819a033e06780dd95ce037606e80e38312038e21680e381a6038e11d80e38836038e20e80e38942038e10080e38986038e52280e3879a038e53e80e3867e038e56e80e38b0a038e40480e388aa038e0b280e38cf2038e29880e384ee15d206ecad301bb010c06ecacf01bb014c06ec0cd01bb033c06ecae701bb2b4c06ec00301bb0ef406ec41701bb014406ec04301bb0374071c3c101c710e4071c1cb083d037656780dd95ba03763b08084819f203c30840cd959e033602980cd959603360b180cd9022033617280cd860e033609880cd845e033616280cd95ce033614d80cd93de1c5a021cacf0087000c021c05100871094021c1ef00872b54021cad300871004021c16500870214021cadd008714c4021c127008700ec021cadb008703d4021c043019b0624066c989083d010e0f7804395aa010e56780439596010e569804382ca010e2988043824e010e01d804395b6010e2a58043822e010e0908043877a010e212804387ea010e57380438e12010e5998043882e010e066804393ea010e14d8043883a010e3e080438406010e1418043850a010e0c880438386010e56480438016010e04980438232010e0da80438222010e1ee8043816a010e06780438786010e3d680438e96010e38080438286010e0718042819b2914066ca7d019b16143a140858316021620e875c80a32b4c028c00300a30594028407b959e01ee0c4807b896e0e32028c07b00a32b54028c68500a3149c028cadb00a301ec028c0dd00a32b54028cacb00a32b3c028c3bd00a310cc028c08500a31f04028c38d00a3) (ReplayFast.packedGroup 6 0x364c00ac00f002b009c00acd43002b000c00ac599002b02cc00ac9f1002b2b3c00ac3c3002b26fc00acadd002b0bd400ac45d002b183c00acad1002b1f8400acc63002b00a400ac319002b068c00acd05002b03c400acd39002b0c1400acd9f002b17c400ace0b002b0fac00acdd3002b007c00acda3002b17cc00ac5fb002b0fb400ac01500db0d3c036c5f700db10bc036ce5f00db1834036c18900db1054036cadb00db0bf4036c28d00db2b24036c0bb00db08d4036c7eb00db26d4036c42100db3a4c036c0f500db27bc036cf6d00db010c036cfab00db0d94036c55f00db01b4053c4f1014f1254053c33d014f3c64053c809014f39e4053cc97014f1034053cd1d014f0cac053c269014f1884053cf95014f1644316406d86ca01b62af806d959e01b605d806d801e01b6568806d8eb601b6013806d831201b611a806d937e01b656e806d878601b6217806d882a01b617a806d936a01b6210806d80c601b6059806d9eda01b6021806d9f5601b6212806d83d601b603680a784d2029e31080a79f2a029e15180a7899a029e053822080db003c036c1eb00db382c036c02700db2b44036c3eb00db374c036cd9300db350c036c00300db1664036c01f00db368c036cdad00db17cc036c5fb00db0fb4036c9f100db1174036c60f00db1f84036cc6300db00a4036c31900db068c036cd0500db03c4036cd3900db0c14036cd9f00db17c4036c5f900db1d7c036cacf00db02ec036c75b00db0054036c34f00db17dc036ce5f00db1834036cadd00db08d4036c06300db1004036cc9700db1034036cd1d00db0874036c6bf00db06f4036cf1900db1fac036cad100db01b4065c30b0197023c065c0e501970b0c12e40b3959602ce00780b3959e02ce05d80b381ea02ce05980cb8872032e2198a3e8167000c059c043016702cc065c8010c1502ce56880b2817b2b3c05ec1810981029e38480a7859e029e20080a78eb2029e05b80a78106029e05e80a7868a029e05380cb8952032e23b80cb88f2032e2468158817b2b9c05ec37b017b0db405ec3e908f102ce01380b3800602ce02180b3801e02ce1e680b395ba02ce56780b3817602ce4da80b38aba02ce1c680b389ee02ce0c480b3803a02ce57380b394a229f200ec063003b0f0c00ec417003b128c00ec4a9003b07ac00ec1c3003b0dac00ec111003b024400ec809003b123400ec6a10039009e0078027804e02ce21b80b395b602ce4788448804f010c013c761004f009c059c9f501670f34059cadd016702cc05ec00f017b02f4065c3c3019726d4065c7cf0197101c56d40bd808602f64fa822e80ff1d0403fc74500ff06bc1e3402782ca009e4fa802794fa009e4fa80278166009e06680278786009e007802783de009e4da8027819e009e57380278006009e1d2802795a2009e56780278086009e56580278176009e3ad802781ea009e0f5802783e2009e1e6802795ba009e2c28027817a009e065802785ea009e06a802780fe009e06e802795b6009e070802786ea009e19280278806009e1b580279012009a070cad101c31d6c070c1eb01c307c4070cacb01c32b74070c9f501c31244070c35101c30d6c070c0f301c311e4070c75101c325c4070c2c301c30444070ca4901c306ec070c38f04b901fe573807f95a201fe567807f801e01fe021807f959601fe05d807f8eb601fe0f5807f83e201fe56e807f961601fe1eb807f8cc201fe088807f821a01fe0dd807f887601fe0fd807f844201fe047807f87ce01fe03f80e1858603862aa80e18d0a038624880e188ee038629880e188be0d5a05ec585017b02cc05ec9f5017b003c05ec1ef017b033c05ecacf017b000c05ec043017b2b2c05ec0bb017b03d405ec3a5017903763ad80dd9596037656e80dd86de037603580dd8e62037629f80dd8952037606d8478804f1154013c3f3004f1f0c013cae9004f1864013c0270295033e00180cf8086033e403860a819b010c066c9f5045d03161178042817b2b9c05eca45017b1c2405ec38f069102ce05980bd8ec2010a059c003016702f4059c0b3018b0e2457340b3801e02ce00180b3808602ce05e80b3818a02ce4da80b3878602ce05980cd874a033627480cd959e033625b80cd905e033616282ce818b141456740bd959e02f605e80c590222b2a05ec505159d02ce21280b389e602ce27480b3959e02ce25c80b3896e02ce00780b3800602ce02180b3816602f656880bd83de02f656580bd817602f616780bd900e02f616280bd95ce02f640980bd8a9a02f61bd80bd814e02f60b28242816b110405ac84b078d02ce21280b383de0e9203dc5a5159501e656d8079808e01e62ad82fa808f2b6c023c96d04f9010e0b28043801e010e56a804383de1a2a007c165001f003c021c043008f000c023c761008f0e94059402f930a00be520802f871e00be4da802f94f600be2c2802f89260dea007c043001f02cc007c043001f1d84007cacf001f2b2c007c013001f02ec007c00f005f000c017c295005f011c017c02f00f316ec03cc1c914fd010e0b2804380f2010e0218ad080f3000c03ccacf00f32b5403cc01300f329dc03cc9ef00f32b2c03cc0bb00f31ebc03cc29b00f301e403dc59b00f7080c03dc24500f71b743d340798d1601e621281c880872b54021c3070087195c153400f8086)) (q (ReplayFast.packedGroup 6 0x3e56a800f82c61352004cacf00132b2c004c0bb00130024007c16501e9002656780099596002605d800980060026004800f82c6003e009800f801e00565688015802a00760c8801d830e0076564801d8ade00760398740802b200400acacf002b058c00ac013002b02ec00ac003002b102400ac38d002b107400ac2c1002b107c00ac4bd002b148c00ac525002b112400ac1db002b0afc00acae7002b005400ec1ef003b129c00ec051003b105c00ec195003b09241cc40158ed20056342801592ee00560a28015878e00560458744801f2b2c007c009001f2b3c007c163001f004c007c0bb001f000c007c00f002b064400ac187002b2b2400ac56f002b01cc3a0400f8012003e567800f9596003e0b1800f8026003e05d800f883a003e375800f8cae2a0a004c165001301cc004c16500132b3c004cacb001302ec004c003001317bc004c2cf00130e24004cad100130b14004cae700131574004c009001f2054007c38d001f13dc007cac9001f0644007c189001f062c007c56f001f1d04007cadd001f29d4007c9b5001f1634007c01d001f10cc0ed4009959e0026001800993ea00262588009897a002628d8009948a00261c7811880072b2c001c04300071d84001cacf0007003c001c02700070024001c38d00070624001c18100070644001c0bb0007058c001c0f500072054001cac900070054001c003003f021400fc7d5003f1d0400fcadd003f07bc00fc39f003f14c400fc3dd003f0f5c00fc299003f048c00fc03b003f2b9c00fc1c7003f007c2514009959600260b280098006002602180098012008656880219002182a004c04300131d84004c0270013000c004c00f00132b3c004c015001300a4004c18b00132b74004c0bb001302f4004c02100130024017c189005f0714017c1cb094500a6013838c8013000c004c01500130024010c29915cd00260078009804e00265678009817600260018009808600263b480098bde00265688009817a002607a8009802a00260048021832200860c38021831200863ea80218e82008656480218116008600f8021815a008618880218a66008620b802185320c9200fc749003f1c8400fc047003f01e400fc9ef0afd00260138009800600260218009801e00263b480098bde00265688009959e002605d8009817a002607a8009802a002600f80098012008621b8ada801310cc004c98500131da4004c8af001319bc004c437001310b4004c42700130894004c00900432904010c40500430794149401f959e007e013801f8472007e007801f8006007e021801f8ed2007e2f7801f95a2007e05d801f81ea007e00f802195b60086293802180ca00863988021804200a6120802986c200ba00fcacf003f02ec00fc003003f010c00fc00f003f009c00fc769003f17bc00fcad1003f08e400fc985003f005400fc66f003f11ec00fc01f00532b74014c77700530a64014c39100531614014c1110053092c014c24106f5007e457801f8086007e007801f804e007e567801f8176007e001801f8ed2007e2f7801f95a2007e11c801f930a007e07a801f802a007e00f8029893200a61638029804200a6129802980ae00a62f18029959200a642080298d6a15fa00fc00f003f009c00fc043003f1da400fc015003f2b3c00fc0bb003f000c00fc5ef003f2b4400fc239003f261400fc66f003f22bc00fc0f5003f007c014c4ab00530dbc014c0210053019c014c0570053178c014c68100532b24014c84100530784014c3c7063900860e88110803f003c00fc043003f009c00fc063003f2b3c00fc0bb003f000c00fc769003f17bc00fcad1003f08d400fc75b003f07ac00fc01f00430174010c545004301ac010c72f00431cc4010c31b0043153c010c75100431a84010c0db0c31007e567801f801e007e013801f8176007e07a801f8006007e021801f8ed2007e2f7801f95a2007e11c801f930a007e457801f803e0086014802193de008605e8021802a008633d80218d2200860368021822200861258021848200861b08021959e008605d802180f60086007802181ea008601080778e6601de1db802e80db019c036c05700db1a04036cac900db02d418e4029802a031200fc28d003f105400fc67f159100565678015802a007e4088aca802b059400acacb002b000c00ac043002b005400fc8010c15005600180158086005600a801f95ce007e403860a802b003c00ac015003f10b400fc427003f009c00fcacf003f02ec00fcad1003f02f400fc225003f2ccc00fc9bf003f2b7400fc0f5003f02cc00fc3c3003f000c00fc043003f119c00fc375003f1a6400fc75b003f072c00fc1c1003f073c00fc60b003f0ca400fc235003f01ec00fc111003f024400fc807003f0b1400fc6a1003f036c00fc24b003f08ac00fc1e3003f19e400fc0ff003f040400fc077003f07a430c4015801e0056567801581760056059801594d200564da80158786005600180158086005600a801f8bde007e212801f894e007e20e801f8302007e0c486f2802b010c00ac003002b005400fcae7003f201c3054015801e00560138015959e005605d801595a2005605e8015808600564da8015937e005656e8015802a007e00f802989ee007200fcacf003f02ec00fc0b30839005600180158086005600a801f900e182a00acdad002b) (ReplayFast.packedGroup 6 0x80c031c01d00c71c8c031c8f900c70964031c5a700c72b24031c05b00c715bc031c70f00c71d1c031c3a100c71ca4031c2110c4d014656780518006014625f8051804e01464c4805195b601464bf805192e60146565805181760146573805180c60146162805180ce014640880518e6201460288077804201de56980778a1201de0298077898e01de0a78077851601de04580778bca121a010c02100ef01fc03bc57f00ef022c03bc51d00ef0644036c0a915b9019e0318067858a019e5738067959e019e0018067897e019e25e80678012019e01380679312019e56d806792fe019e4b980679596019e05d80678802019e2928067828a019e045806780ce01b6569806d8a1201b637e806d875a01b6029806d812601b6087806d83fe01b602d806d80b201b6147806d959201b62f2806d8d6a01b6267874680cf0514033c08b00cf2624033cadb00cf25fc033c97300cf0e94033c3c700cf2b44033c74b00cf01fc033c72f00cf0e14033c72300cf0824033c11f0ea9018e5738063959e018e0018063897e018e01380639312018e56d806392fe018e4b980639596018e05d8063859e018e40880638e62018e028806380ae018e56980638552018e2848063808a018e34286fc80bb2b4c02ecacb00bb02ec02ec73100bb1cbc02ec2af00bb198402ec50700bb07dc14440578042015e1e380579592015e3a2805782ae1892028c73100a32b9c028c3d900a31464028c03b00a32b4c028c2a900a31cac022c08f008b02541b6403b959600ee1e3803b8e9200ee18e803b8e4600ee564803b80b21cca014cacb005302ec014c4e50e61009e0b2802780e6009e56780279596009e0138029801200a60018029808a00a618780298f5e00a601d802991f200a612c80298052169a01dcacf00772b2c01dc0bb0077178401dc03b00a30dc4028c3ab00a31c14028c70d00a3016c028c11100a30904028cad100a31b74028c01300a3116c028cadd00a3159433a4013959e004e1b880138406004e2cd80138a5a004e1c0801384f2004e00980518822014629d858e808b2b3c022cacb008b009c022c009008b0114028c8f900a30964028c5a700a32b24028c05b00a31ad43824045959e01165658045804e011605d8045801201160018045846201160c880458076010e56780438026010e3a080438116010e342814480772b3c01dcacb007702ec01dc3d900770f7c01d402795aa009e3b08026805f080c06c4027959e009e00180279596009e013802f95ba00be021802f8aca00be05d802f801200be022802f805e1782022c3ab008b26fc3a0404395aa010e56780439596010e05d80438012010e001804387b2010e1ef80438086011647c804591e2011656d8045808a01465688051874a014602880578c22015e162805788b2015e225805789c2015e110805780a6015e087805780b6015e02c838680a70254029c09b06e501462928002808b2b2c022c0bb008b139408640438006010e1ef804387b2010e56780439596010e05d8043801200ee567803b8bc200ee565803b846200ee1b8803b8e6600ee0c8859e804f2b54013c761004f000c013cacf004f2b2c013c0bb004f0024013c02700772b4401dc03b008727d4021c4b10087101c021ca4700872b6c021c35500871f1c308403b95aa00ee00f803b88961842013cacf004f2b2c013c0bb004f0024013c027005f23e4017c259005f1324014cac90053016c2624027959e009e001802787c2009e05d80278012009e2f080278756009e1f580278802009e5698027828a009e079802783361902010c6b500430e7c3a0401f87c2007e22d852c802b021c20d400f8e82003e16a856e80130594004c4d500132b3c004cacb001302ec004c0f500130024007c003001f003c00ac015003f064400fc187003f2b2400fc811003f15bc00fc82d0e8100764fa801d89620afa00acad3002b2b3c00acacb002b02ec00ac409002b0e3400ac537002b27d400acad1002b0afc00acae7002b07bc028400f959e003e565800f8176003e001800f801e00560c88015830e005656480158ade005600a801d878600760398740802b1d8400acacf002b003c00ac187002b2b2400ac009002b2b4c00acacb002b02ec00ac003002b005400ec4b1003b149c00ec3eb003b2b6c00ecad1003b0f9400ec52d003b0f841864015959e00560078015800600565658015817600560c38015959200562b78015832200563a0801580120056569801581ea005600a801d831200761de801d803a007e568801f87ea007e167801f87ca007e573801f858a007e20b801f8e86007e53a8a44803b2b4c00ecacb003b0fac00ecacf003b07dc00ec0bb003b1d6c00ec187003b2b2400ec56f003b064400ec741003b1d2c00ec189003b0ef400ec18b003b146c00ec9bb003b2b7400ec053003b011400ec063003b070c00ec1c7003b048400ec117003b09d42534015959e00565658015817600560c38015959200562b78015832200563b48015936a1d02007cacf001f2b2c007c0bb001f03d4007c003001f0024007cad3001f0ef4007c409001f0e34007c23b001f14dc007c9f5001f12f4007cad1001f0afc007c449001f2914007cae7001f0e3c007c509001f1624007c417001f0464007c709001f09dc007c4a7001f1a14007c5210291002656580098012))) (q (q (ReplayFast.packedGroup 6 0x2b63428144814f1acc053c3b7014f0ec4053c09b014f1a1405b409b95a2026e330809b8442026e273809b86fe1a7204ac5b1012b26fc16c408f9592023e2f6808f8f66023e09e8572810f000c043c0bf010f02ec2384085800627ca03fc58500ff112c53d403b8076020203ccadb00f31d8403cc00300f315ac03cc59100f32b2403cc08b0f6101c61798ada80af18141d340478b0a011e2848a7e807f022c3a04033800600ce019803f93e600fe3b4803f958200fe16a803f95be00fe268803f95b600fe565803f807e011e1a580478992011e47c8047930a0aca01ec08b0e8100ee1f3805680670594019c07f0067000c019cacb00670d2c019c03b006700cc01ec769007b132401ec05b007b15ac4c2403b806600ee03f803b936a00ee3b4803b800600ee565803b845a00ee1a5803b959200ee293803b8d8600ee56d803b95be00ee186803b84e200ee01d803d8d0a051201dc3e1056900ce03f80338ed200ce0018033806600ee359803b959600ee1dc803b869600ee56d803b807600f6404803d930e00f6564803d88ca01c2019c003006700cc01ecacb007b0ee401ec367007b2b7c01ec809007b1acc01ecadb007b26d401ec769007b2b0401ec003007b01e401ecac9007b111c01ec0470afd00ce03f8033936a00ce3b4803395a600ce56f8033959600ce1db8033877200ce1d88033869600ce2c5803395b600ce4578033901200ce37e8033829a00ce29880338f4200ce045803395ba00ce1c88033856a00ce3a080338ce200ce088803387b200ce0c88033907600ce1108033807a00ca03fc00313e501e6565807988ca01e605c8079829a01e60a280798146144a03bc33515b500ee35d803b8b2200ea03acac900e30534038c0750289019e1058ad280c70164031c33900c72b24031c39900c7084c297405d8efe0b3a02bc053021d01460968398808b2b2c022c04500a30e64028c339099101161238aca80872b2c021c065099100fe4c283388007000c56f403b930e1742017c4cf0e8100a61358ad2804f034c20a402194b229e2001cabb000500764d6801d937a0e8200acadd002b116c09540138afa2b3a005c7f515a9002652b85b080070594001c02700072624001cadb00072b3c001cacb000702ec001c0030013002c004cad500130c3c004c7af00132044004c42500130024009c3ab00270054009c013003b116c00ecadd003b15943a04015959e0056565801581760056398801586e2005601f801587b200561fc8015820e005656480158ade1d02004c00b00132b54004cacf00132b2c004c00300130c3c004c009002b009c00ac0bb002b109400ac811002b1ebc00ac97f002b27d400ac4b1002b005400ec01d00430084014cad300530e8c014cad100532844014ca45005323e4014c2590053169c014cac90053016c014c6b5005315bc014c70f00531d1c014c3a10053085c014c2110a8500864c4802195b600864bf802192e6008200ec989003b2b6c00ecacb003b109400ec97f003b25cc00ecae7003b122c00ec02115a50056292800280171d84005cacf00172b2c005c0bb00170074005c0150017002c014c3ab0085002e00e800b9596002e005802988b20b3a00ac027002b2b3c00ac003002b007400acacb002b002c00ac459002b262400acadb002b02ec00ac3d9002b0f7c00acacb002b2b3c00ac371002b00bc398400b803a002e013800b9312002e56d800b959e002e565800b8176002e001800b8076002e162800b8052002e00580159022005606480158756005600a80458a7601163a08045959201160a280458a3a01161c5812a8017000c005c027001725cc005c98900172b6c005c03b00170074005c97f001700a4005c2c500172b9c005cacf00172b2c005c0bb00171004005c1450017022c005c04500172b4c005c509001701c4005c5df0017007c005c52d00170fe4005cadd00170f0c005c4570017153c005c1410017121c005cac900170e64005c7290017138c005c6230015011620580458322106a014c2c500532b3c014cacb005302ec014c3d900530f7c014c029008b2b44022c44b008b2004022c4e1008b0884022c0530e6100ee573803b803a00ee013803b92fe00ee4b9803b959600ee567803b800600ee01d8045859e011640880458756011602b804595a601162848045803e011656e80458aca01160a083fc80772b9c01dc01d0077009c01dc98900772b6c01dc97f007725cc01dcacf00772b2c01dc0bb0077000c01dc3d900770f7c01dc6110077204401dc37100771cc401dc03b008b00fc022cad3008b0884022c509008b0aa4022401d804e00764c4801d95b60076567801d9596007605d801d8006007625f801d80a2007600e805d8a1a0176403805d901e0176568805d8e5e01761908730803b014400ecacf003b000c00ec4bf003b002400ec027003b262400ecadb003b25fc00ec973003b2b2c00ec0bb003b0b3c00ec811003b018c00ec057003b2b4c00ec05d003b066400ecad1003b0074033c8f900cf0964033c5a700cf2b24033c05b00cf1ad4033c56f00cf1c3c033c74700cf0e84033c21100cf085c2a0405d9596017605d805d897e017602e806795a2019e00e806784b2019e56480678d6a003a031cacb00c702ec031c73100c712fc031c3d900c700a4031c03b00c70364031cad100c7) (ReplayFast.packedGroup 6 0xc013c6b3004f00b4013c08b004f00ac013c033004f158c013c261004f0f0c013c9bf004f26ec013cadd004f0e84013c04d004f2b6c013c331004f10cc013c003004f1acc013c761004f00b4013c08b004f0214013cacb004f021c013c02b004f0984013c563004f26ec013c3a1004f0f0c013c033004f26fc013cadd004f0134013cadb004f0cc4013c089004f2b24013c80f004f2b9c013c4f1004f129c013c467004f11bc013c345004f0ac4013c313004f0924013c12d004f105c013c483004f12dc01340478b0a011a016c1650059011e2258a7c805b00ac016c80f005b2b9c016c801005b2b4c016c003005b2b2c016c085005b021c016cadf005b2b0c016c6b3005b1d84016c02d008f00c4023c4c9008f0434023c05b008f0734023c56b008f1c3c023c1dd008f1ed4023c6d1008f1eb4023c7b3008f011c029c22f00a7014c02bc08100af1d9c3a7403b900200ee569803b901e00ee162803b95be00ee561803b94ee00ee03f803a80632b2c018c08700632b7c018c58b00631a140a6402d8ec200b6001802d80ae00b60168031887200c62188031886600c656d80318bae15aa016c057005b00ac016c80f005b2b9c016c801005b2b4c016cacb005b0214016c087005b2b7c016cac3005b00cc016c4c9005b0434016c02d00630034018c14500630534018c15b00630484018c07700631284018c4a7006300c418b4077878601de2948a7680af00ac02bc80100af2b4c02bcacb00af021402bc08700af162c02bc14d005b1a1456f402b800600ae565802b810a00ae043802b95be00ae568802b8d6600ae3b0802b85aa00ae053802b811600ae015802d8a7600b601680578786015e4d58057937e015e3a5805795ba015e0ae80579616015e04180578112015e56480578562015e2678057839a015e0f580578a4e015e3ad80578992015e0888057891a015e33d80578d22015e56d8057876e015e06d80578002015e3a880578c32015e17e80578ae2015e08280578ab21ae2015c0a700572b2c015c2d500571d84015cad10057000c015c0850057021c015c07900572b4c015c07700571324015c05b005702d4015cacb00572b44015cadf00572b0c015c2d50057000c015c0850057021c015c0a7005701e4015cad3005701dc015c10d0057037c015c0db00571324015c02b00af016c02bc08b00af1d8402bc6b300af0b1402bc03300af158c02bc74b00af0f0c02bc9bf00af133c02bc4f100af129c02bcadd00af010c02bc20d00af0dac02bc47d00af11e402bc08300af2b6c02bcac900af023c02bc1d300af2b9c02bc057015b11fc056c1ad015b0674056c44d051d01de56f80778ec201de0018077959601de16a80778d0a01de04580778d6601de0428077810e01de47c8077877201de1db807795b601de2b180778e9601de1308077878601de4df807795ba01de0448077890201de56480778d3a01de158807782aa01de26780778cce01de3d68077886601de3888077892a01de102807680f3029c03ccacb00f32b7c03ccac300f30b5403cc76100f3000c03cc6b300f32b4403cc08500f3021c03cc03300f314f403cc80700f32b9c03cc079015b1324056c10d015b016c056c0db015b037c056c0ad016b10e405ac4330ad502b628180ad815a02d656e80b5879a02d62d880b58fca184a056c479078101e64028079814e01e60458079959601e656f8079958601e616a80798ec201e600180798d6601e60428079810e01e647c8079877201e656d8079812a01e63a080798e9601e656e8079878601e64dd8079878e01e6044807992ea01e656480798d2201e603c80ad856202b605a80ad886602b624a8680814f029c056cacb015b2b7c056cac3015b0b54056c761015b000c056c433015b10e4056c56b015b10c4056cadb015b175c056c4eb015b1acc056c2c5015b0214056c087015b02e4056cad3015b1a1405640b9800602e656580b9810a02e616280b98d6602e605380b995be02e616a80b98ec202e621980b9887202e62b580b9886202e656d80b98bae02e627580b9810e02e602d80b9812202e61db80b9813602e640380b98d0a02da053cacb014f2b7c053cac3014f0b54053cad1014f0214053c087014f029c05ccad3017302e405ec10d017b02cc05ec685028902e656580b995be02e616a80b98b1602e634280b9810e0532053c0a701732b2c05cc2d501731d8405cc00301731acc05ccad101730b1405cc0850173021c05cc53d017302e405ec05f017b026c05ec3b7017b132405ec503017b016c05ec1cd017b12d405ec4b9017b1c3c05ec56b017b1a7405ec97f017b069c16640b9900e02e629e80b9858a02e656f80b98d0a02da053cacb014f2b7c053cac3014f0b54053c003014f1acc053cad1014f0b14053c085014f021c053c0a701732b4c05cc6850173051405cc0b301731cc405cc10d01732b6c05cc8f901730ec405cc0ad0173020405cc4cd017329dc05cca7d01732b9c05cc3c301732a3405cc4950d3102ce07280b381ae02ce27280b38d420d8a056c145015b000c056c3b7015b0ec4056c09b015b0204056c3d706c5029e56580a795be029e56180a785aa029e3b080a78006029e35980a795a2029e16280a7810a029e04380a78a7a029e40380a7812a029e56e80a7814e02b608680ad81ca02b606b80ad8d42)) (q (ReplayFast.packedGroup 6 0xf6278803d88b629da01dc4630077137438240278d66000a004c003001327cc004cadf00132b74004cacb00130b54004c009004f0034013c5650c75002600180098002002656f80098012009e1ae8027925e118a004c04100132b7c004c00300132b74004c9bf0013009c004cacb00130b54004c00900772b4c01dc03d00770e4401dc03b009305f4172403d801200f6569803d95be00f6561803d800600f6000803d93e600f6013803d95ba00f6020803d8ec200f6203803d95b600f6565803d85aa00f64df803d8b6200f6385803d80ba00f601d803d92fe00f602d803d80c600f60d285b480772b2c01dcadf00772b0c01dc2d500771d8401dc003007727cc01dc34b0077184401dc401007700f401d400995be0026561800980060026000800993e60026013800995ba00261e68009808200263b08009880e002656d80099596002616a8009937e00262d880098696002640080098ede00263b58009801201261c1804994a201261d280498032012657380498e6201261e880498e6e012636980498d46012636880498742012603180498c8a012647c85a680831acc00140318a8e00c60388694804f000c013c001004f27cc013cacb004f2b7c013cac3004f00cc013c407004f021c013cadb004f1d84013c2d5004f009c018cadd00630dbc018c02d006310e4018c5c3006313c4018c45b14ed00b62318030804f000c013c027005b2b44016cadf005b2b0c016c761005b2b2c016c2d5005b1acc016c001005b27cc016c407005b2b6c016c087005b26fc016c3cd005b104c016c49d005b158c016cac9005b00f4016c565005b179c016c081005b02cc016c3ad021d009e568802795a6009e56580278006009e000802793e6009e1a5802795be009e5618027880e009e3b0802785aa009e56d8027804e00b656e802d86de00b6016804188b601062e1804188c600c619c803191f21322016c033005b000c016c001005b27cc016cadf005b2b0c016c407005b2b6c016cacb005b1d84016c2d5005b009c016cadd005b0dbc016c6b3005b0d2c016c02d00630f0c018c7cf0063170c018c63d08c500b6001802d95be00b6561802d93e629da013c003004f1acc013c9f3004f0254013c027005b1844016cae707a100ae15e802b837e00ae4d58a7e804f2944013c003004f27cc2d8400f817e003e05d8688801b0f0c006c529045d0006565800195be00065618001800600060428001810e0006013800182ca00060158001805a00062128001859e00060f780018d660006000800d8116003629d800d937e003602084ce8003000c000c6b3000307bc000cacb00032b7c000c69100031a14000c67b00031094000c08700032b0c000c14500030534000c0a300030004006c069001b29dc006ca83001b003c006c3df001b2b24006c123001b0b9c006c05b001b012456d4001800600065658001810e00060a6800183e600060f680018d6600060f78001884a000629c8001825a0006569800182420006018800182b600062648001821a000602d8001801a000638780018caa000657480018db6000636e8001800201363d6804d95d60136230804d822a1e12016c02b005b2b7c016cac3005b000c016cacb005b009c016c165005b0214016c087005b00cc016c02d009b022c026c6b3009b1d84026c611009b158c026c261009b0f0c026c9bf009b26ec026c811009b2b74026c12d009b0224026c04d00a72b24029cadb00a70ac4189402d805600b656f802d958600b6001802d959600b6013802d82ca00b6042802d810e00b63b0802d8c2200b6342802d8a0200b60a2802d829a00b6016805395a605f2016c0a3005b1844016c003005b1acc016c165005b021c016c539005b1dbc016c281005b01a4016c195005b29dc016c3e1005b0f7c016c123005b016c016c391005b15ac016c5b512fd00ae56f802b958600ae001802b959600ae013802b82ca00ae042802b810e00ae015802d811600b60168053884a014e167805383de014e359805388c2014e2678053937e010615885d8805b00ac016cacb005b2b44016cadf005b2b0c016c003005b009c016c165005b0214016c087005b00cc016c6b3005b1d84016c611005b1f44016cad3005b1404016c657005b16c4016cadd005b0224016c271005b03cc016cac9005b0f0c016c13b005b0ac4016c04d005b1c44016c97515b500ae565802b95a200ae56f802b958600ae001802b804e00ae0b2802b810a00ae043802b805600b6212802d8e1200b6167802d8d0a00b60f7802d8d6600b60a2802d829a00b6059802d814600b6398802d821a00b6088802d80be00b656d802d876e00b62c5802d80b600b6198802d844200b604d802d95a600b6382802d808200b61c7802d899a00b60ee802d930200b6132802d896600b62bf802d840e0a7a015cacb00572b44015cadf00572b0c015c02700570594015c0850057021c015c76100571844015c68500571404015c1450057195c015c5b10057194c53e402782ca009e01680278116009e01580279002009e56980278006009e5658027810a009e043802795be009e35980278ec2009e01380538a76014e4d58053937e014e4dd805395ba014e58580538112014e56480538562014e2678053839a014e29380538992014e56d80538626014e09680538d0a185a013c761004f) (ReplayFast.packedGroup 6 0xdc56e406593ea01965258065875e01965078065942201962798065895e0196111806595a20196002824280c7060c031c18d079101764fd805d91d614d202bc8e100af23ac3fc40538efa2b9a026c77905bd012652f8410808f0f54296404587b60882021c2030471010631b8041870a010614b8041832e0ff201fc9f5007f146c1dd403d83ba00f63a0803d8e9600f6130803d835216f201dcb0106e100ce564803381821c8a016c9bf005b16fc3a2402b95a600ae2d0802b844600ae52c86bc804f1acc013cacf0f6d00564b98015949600560ed8015941a0042007c8470cbd003619f800d915e1282004c05b0991001e4f987b280032b7c000cac30003000c000cacb00030004003c9f3000f0024003c425000f0594003c709000f0034003c34b000f003c003c1ef000f0d64003c2cf000f1004003c3a5000f001c00ac0f5002b291400ac38f002b027400ac047002b138400ac78b002b186c56d400795be001e00480078006001e0008007801a001e56180079596001e4f980078696001e384800782ca001a007cacb001f000c007c001001f27cc007c34b001f0034007cadf001f2b0c007c009001f1c24007c165001f1094007c407001f1e5c007c6b3001f2b6c007c007001f00ec007c97f001f003c00ac015004f0064013c027005726fc015c81100572b74015c3e5003d009e56980278006009e359802793e6009e54180278e92009e2c28027842e009e2e080278bca009e27080278516009e02d8027824e009e1fc807a802b003c00acad3002b000c00acadf002b2b2c00ac001002b003400ac6b3002b27cc00ac34b002b002400ac425002b00cc00acac3002b059400ac709002b001c00ac03b002b10e400ac407002b2b6c00ac3cd002b2b7400ac36f002b0054013ca77004f0f0c013c9ab004f2044013c257004f1004013c601004f016c013c531004f12b4013c11d004f049c013c2e9004f0fe4373401595be0056561801580060056000801593e60056006801580120056212801582ca00563848015959600561a58015800e005601580159022005612b8015859e005626e85cc801f0004007c003001f2b7c007cacb001f0034007c6b3001f27cc007c34b001f0024007c425001f2b0c007c165001f1c24007c007001f00ec007c97f001f1e5c007c5ef001f20442bf40078006001e359800793e6001e3cb8007884a001e29c80078d12001e09680078b9e001e34e800795a6001e3d680078eea001e29d800794ee001e54180078b0a001e14380078e82001e3a480078206001e3358007842e001e1ca800783aa001e003800f8102003e076800f949e024a006c003001b2b7c006cac3001b0024006c709001b0594006c425001b0004006c9f3001b2b2c006cad1001b0d2c006c00f001b0054006cadb001b0034013c1ef004f03d4013c065004f0b3c013c401004f2914013c1db004f0444013c091004f1e3c013c06b004f0e3c013c0b3004f1bf4013cad3004f0254013c389004f2b74013c0f3016d003600a800d95b60036565800d95a200360068027801e009e00180278002009e4f980278696009e56f80279586009e00480278e12009e0b28027884a009e016802792fe009e4b98027804e00f600c803d807a00fe56e803f86de00fe22d803f87c200fe063803f803e00fe148803f849e00fe2b1803f899e00fe330803f80b6044201ec5b1007b26fc01ec297007b161401ec37715a5009e00080278006009e56f80279586009e56580278012009e2128027802a009e56d802793e6009e56880278696009e0b28027805a009e4b98027801e009e1e6802795ba009e1b78027804e00f6569803d8e6200f6059803d805600f61e1803d825600f6148803d959200f628b803d833200f61da85928057000c015c9f3005708bc56f40278006009e4f980278696009e016802792e6009e4bf80278afe009e20580278786009e148802781661cc200ac003002b000400ac9f3002b2b7c00acac3080d0036001800d800200364f9800d801e003634e800d959600361a5800d95be0036561800d80120036384800d82ca0036203800d95b600360068015837a0056021801581ea00561a084fe801b000c006c001001b27cc006cadf001b2b0c006c407001b2b6c006c009001b0594006c709001b003c006cacb001b1094006c34b001b00b4006c97f001b25cc006c027001b2b74006c36f001b1a74006c00d002b0f8400ac45b002b0054015c29100572b24015c46d00570514015c03d0a750036000800d8006003656f800d95860036565800d80120036212800d93e600361a5800d82ca0036203800d95b60036016800d92e600364bf800d801e003634e800d8e120036015800d95a60036105800d887a003653e800d808a00362c2800d875a003201ec451099d009e34e8027884a009e00180278b62009e4df80278b0a009e0df802795a6009e1058102801f1acc001400d876a0a22004cacb001300f4004c001001300cc004c00300132b7c004c581001327cc004c0270013003c004c009001b2b0c006c407001b1d84006c2d5001b2b6c006c36f001b1f3c006c685001b13c4006c00d007f00fc0a2403d800600f6565803d800200f64f9803d804e00f6007803d801200f656f803d958600f6019803d880e00f63b0803d95b600f61b7803d807600f621c803d8b86)))) (q (q (q (ReplayFast.packedGroup 6 0xdbc036c43900db0474036c4a900db0d5c036c0fb00d9040e07181039592040e01281038b0a040e0478103829e040e02b81038f5a040e39d868e81d7037456a40978f5a040a049c21f002901b64c4806d95b601b6071806d959201b6074806d95ba01b6175806d80b201b6036809381d60ffa046c16500610116378804595be011608280458126011609c8045957601163768045823a01164c4804595b601164bf804583ba011637c80458872011604b8045821a01162bf8045827e01163a48045824e0116045804595ba011656980458732011632780458bca0116564804586de011610b80458a8601161758045806e011629280458a3e01160d08045808a0236565808d805e023209ccadf0273041409cc085022d024e378809395be024e08280939312024e4bf809383ba024e37680938dea024e37c80938872024e55d80939596024e0ab80938786024e4df80939356024e12b8093810a024e3d68093853e024e0a9809382b2024e53e809393e6024e567809395b6024e56e809386de024e5688093812e024e01780938116024e09c809386ae024e27e80938dce024e04f8093876a024e330809282b32aec0acc58502b3037401241579576055e37881578dda055e53d8157827e055e1cc8157842e1d220a7ca79029f2e1c53d40218042053e5c3827a829b2b240a6c0c3029b0bdc01a412595a6049609081258446049609280f280671ad40194087937a021e4d6808681bb037456f414b88720312072c0e5029719840a5c4f902970edc0a5c3db05ad052606e8ade80932b4c024c0cd0091051e56781478472051e1b881479602051e0938ac8828b06440a2c0430a1502460718ac880af27d402bc79f00af010c02bc203007500be01780908003000402b402d805a0242015c02b0121050e23a809082831fbc048413d8c6a024209dc5ad012104e61768090826f06cc048413580021fe2098c7ff012104be3218090825717a404841298eae0242093c5a90121048e2e5809082431684048411f84da024208ec38b012104661fb8090822f123c0484115894a0242087c49f0121043624e8090820f1064048410588020242080c40f012103fe150809081e7000433640f18d060242074c5bf0121038e2db809081c3180c04840df8cee024206ec6850121036e332809081b317ac04840d78bfe024206ac5fd0121034e31f8090819f197404840cd8c920242021c043159d032e04880cb82ca2032036c09100db022c036c5bf00d9032609c80c9825e04da022c52d008b011c02240c58cb22b6a058c00101630244058c0bf016302c4062c2510cd902f604880bd82ee02f60bc843e81772ab456f409180022b3200ac547002901d653582aa80d32b9c034cab3041d00c61528078803302fc08640158a56005601883ca80071094001c6b3000707bc198400195be00060018001802a0006000801995aa006655d80188007000c4f9401582ca0056001801593e6005600a8069800201a656a806980d203ba00ac075002b000400acad5002b000c00acacb002b058c00ac0bb002b26ec00ac9ab002b1acc00ac817002b02f400ac425002b07bc00ac0c5002b2b4c00ac9f3002b14e400ac69d002b0af400ac0150123022404840c595aa031656580c582c60e8a05ec001017b2b5405ecacb017b058c34540bb800202ee56a80bb959602ee0b1806880eb000403acad500eb01d405dcacb0177058c1704075800601d603a80bb800202ee56a817c8173144405cc45b008d02de57380b79236077a05ac6b5016b1ce405acac9016b1a9c05ac0c1016b080c3914013959e004e24280139602004a059c38f0167133452040ad950602b632b8078814f02c41e240a38d52132204ec7790d35020e21280838ec20b72040c425008101fe569807f94a201fe14c807f8e761af200cc1650031007e32b82e08033000c00cca7700332a0c00cc0830033161400cc07f00332b7400cc01f00330f8400cc01901032b2c040c0a301031094040407f813a01fe212807f893a01fa04ec0010d1501fe565807f959a01fe0b1807f80fe02760b1809d80ea027604e80788147058c051c0010d1501e603c82e4813b195c541409b828e2b3a03cc07905c1019e3bd806680f30b4c03c40978e96025e13085bc812b0ec404ac4cb0a0501ee564807b811601ee56e807b85d601ee03d82908127025c1fc403d8e0a00f601e870e805f016c017c5e7005f1e0401740918e0a0246387809183ba05a2030c33100c31c34030cadb00c310e4030c061053901d6000807595aa01d60498075800601d6568807595a601d63b7807593e601d634e80758f6601d605f8075959601d60b18075812201d63458075884a01d60c9807580d201d62bf80758e8201d629d807592fe01d611e80758ad201d6335807481271acc0014091900216ca047c58514f90226565808980ee022605f881e810f099c567406f955a126a02ecab300b900260b2800880bf01bc02f4085902e04ea041c6b30005020600180818d66020634480818e8202061388081810e0206335814480ff000403fc0030dc101f60b2807d80ee132203dc35700f700d403dc09f0b4501e60b2807985c201e60008079959a01e62478ade80ef23e456f407180fa1c5a035c6b300d70644035cacf00d71ad4035cac900d72b2c035c0c1047500fe01f8024806f) (ReplayFast.packedGroup 6 0x196c008c59700230344008c20d00232b9c008c2af0023020c008c0210023095c008405f80f2017e567805f8092017e06e805f95aa017e25c805f8026017e569805f94b2017e066805f80be01fe010807f8fe2004202fcacf00bf012402fc07900bf12e402fc01300bf2b7c02fcad300bf033402fca5900bf034402fc0a900bf1cec02fc75506e100c606e803195aa00c60248031800a00c611080318062017e564805f812a017e157805f854a017e2cd805f95ce017e569805f819a017e02f807f817601fa018c0dd00632b54018c0e30063017c018cad30063059401840958092025604a80b595a602d600980b4812b01e404ac4d3012b012404acacf012b020404acadd012b033404aca59012b03dc04ac9f5012b28dc04ac013012b025407fc9bb01ff26ac07fc55301ff017c07fc73b01ff1cfc07fc73d01ff1bbc07fc75501ff03fc0a5c5950297067c0a5c043029706e4386405f80f2017e08c805f817e017e0b2805e812b0084024cacf0093052c024cad300930334024c079009312c4024c0dd00932b54024c0050093054c024c1fb009307e4024cacb0093012404acae7012b053c04ac4cd012b025412d4049959e012603c8049896201260a5804995a60126066804981ba012656a804982a6012610180498c9601220a7c429029f108c0a7c225029f2b9c0a7c4cd029f0abc1c9414b81ba052e56a814b82ca00c203cc0dd00f301e40a5cad3029705940a7407981ba01e656a8079829601e603c815782ae05662cd815982ca0b820abcacf02af2b9c0abc14102af27d40abca5f02af03340abc75302a72b3c0a9c37102a708e40a9c0bf02a72c040a9c09101e501e60a5807995ce01e60a98079959601e6567807981ba01e656a807994be01e60668079816201e61b880798ea601e62cd807982ca01e606e807995aa01e20a9cacf02a703740a9cad502a7052c0a9cae702a7297c0a9c0cd02a700140a9c17102a705e40a9c9f502a712fc0a9cadf02a706b40a9cab302a71a5c0a9c15302af05940abc0df02af03c40abc07302af2b2c0abc66102af055c0acc69902b329140acc16702b30e3c0acca1102b302c40acc10702b31cc40acc05b02b32b6c0acc98902b300c40acc64b02b31af40acc75302b31b940acc71f02b31b8c12f40b1800a02c60b880b1818202c20abcacb02af05940abc00502af05c40abc6ff02af0964058c0910161054e0b2815381ba13520a7cad50061052e06e814b82ca002a0a1c0e3023105065548068827f10943a0413981ba04e615282e282330334079410580b204162e48434820727cc034408181ba020656f808181d20206081808182ca0206005808182e202060bc808195ce02060d6808194be020606e808195aa0206055808181020416325810583be2aca081c0dd02072b4c081c16502072b54081c2a505c1027e3b7809e81f7059407dc0fb02071c14081c1ef0207037416d40fb959603ee07b80fb93ea009a07bc069102d02d64fa80b5902e01a2054caad14f502861d480a18d6618aa04fc9f30f65024e05f84c8811f1094047c76105b50006000808f82da023e12c8ac880f71acc03dc1010b3901a60a48069811e009200dc9f30037006c567405d86861a1a01bc11f006f045c016c989005b2b6c016c425005b02a4016c1ef005b166c016c2d1005b0114016c093005b00b401bc077006f0ee401bc3ad006f0ed401bcadf006f00dc02ec05d00d30aa4034c4d700d32b9c034cab300d32914034c9f500d3009c00d405d9312017656d805d92fe01764b9805d95a601761e3805d8082017656e805d80ba01a635a8069870a01a65648069818201a6175806987de01a610480b480bb2aec00d4037931200de56d8037808a00de049803792fe00de4b98037959e00de35980378e1e00de07b8037959200de0508037811600de074803795ba00de1b7803785d600de02e803795a600de2bf8037878600de01b806986ae01a604f806989f201a603d873080bb166c02ec2a500bb0aa402ec4d700bb2b4402ec71d00bb0da402ecae700bb0174034c069044d02864bf80a192e6028620580a184c2028622880a0805b1094016c989005b2b6c016c0a9005b07bc016c045005b024c01640f7823203de07184508127016c049c059012718a4387404181d20102016c439005b1094016c973005b03dc016cac9005b03ac016cadd005b0434016c02d012726fc049c0e90127024c1c240f7828203de35a80f7902e006a075c989029502a606e8ad48037006c054c0a901d70f0c3a040a9821a02a2055c1650d1502a607580a9930a02a64c480a995b602a602280a995ba02a605480ab8e1e02ae0f787ce8143028456940a995be02a607580a992fe02a64b980a9803602a613080a9881602a622880a995a602a608b80a18b36028626b80a1854a03da036c59b00db0aac0a1401b9596006e4c4801b95b6006e071801b9592006e074801b95ba006e06e801b92e6006e022801b8bce006e0a5801b80da006e074801b95ba006e1b7801b81c6006e564801b85d6006e045801b8182006e01a801b81c6006e564801b81d2006e081801b804a006e00d80a18b0a02861fc80a1829e028605580a1814202a61e1850e80db038c036cac900db03a4036cadd00db022c036c98900db2b6c036c0c100db02a4036c18f00db0bac036c98500db)) (q (ReplayFast.packedGroup 6 0xb656e802d805600b6001802d829200b656a802d959600b6008802d85c200b6042802d8a0a00b60a3802d8f6e00b6017802d8afe00b6051802d93de00b6034802d950600b622d802d8b0a011a015c00300572b44015cacb00570304015cac90057038c015c02b005b1b74016c5ab005b145c093402b800600ae011802b959600ae060802b959200ae39385aa80470524011c68b0047008c170402180422b22008c14900230044015c68b00570b84011c02d159500460a4801195aa0046008802382fa0b82008c14900232b54008c9f300230044011c68b00470b84011c3a90047200c011c59b0047008c015cad10057021405640238d66008e56980238ede008e04f80238112008e52580239432008e09d807a80232aec56f4003959e000e06e800395aa000e001801195a600460be82e080070044001c0dd00072b54001cacf0007000c011c0d50047024c011cacb00472b24011c767011d0046567801193e60b22001cadf00072aec001cacf000700ac001c077000713b4001c4f500072b2c001c3b700070ee4001cadb0007000c008cad100231acc008c9f30705000e567800381ba000e56a80039596000e359800381aa000e564800381c2000e06c8003817e000e56f80038022000e00280038046000e0808003884a000e0018031823a00c62f38031808a00c60888031900600c607380318cc200c6018803995ce00e605280398ff600e615780398a0e00e6086837880632b7c018c33b006306b4018ca0f0063217c11f402b959e00ae359809a80470014011cad500472b7c011c2dd004718e4011c2af00470cec5734021959e0086258802180761c4a00cc00515a1004e07180138d6a00f2006c0d9001b0404006c0ed0f25001e003803e801327dc090400793ea001e2588a48800b0594002cadf000b0084002c009000b0014003c00d000f2b24003c013000f001c56d4013820a2b2a003c009000f001c009c01313e5001e00480078042001e00680079592001e56580078102001e56e8007800a001e47880079312001e0188007800e00664f980198f0e006651f801980e6006607280198ece0442006c0d50285001e0b2800782e2001e0bc8007800e0036573800d95be00360d6800d8042003652f800d80560036018800d81ba003600c800d801a008e2ab802380da0b82006c171001b05e4006cae7001b2b7c006c1ad001b00c4006c077001b1a64006c021001b297c006c02b001b0024006c081001b2b74006c005001b05d4006c0bf001b0354006cac9001b0234006c00d004702bc011c10700470fe4011c0e500472b6c011c64500470fc4011c989004704f4011c79b147d003603b800d80b200363b3800d95b60036212800d810600362e2800d801a008e036802389ea191200cc00700332b9c00ccadf003300c400cc0090033020400ccadd0033001400cc171003305e400cc023003302fc00cc0d50033024c00cc01900732b2401cc0590073198401cc0eb00732b6c01cc3db00730bdc01cc8f1007301941cb402382e2008e0bc802395ce008e0d680238042008e52f80238056008e0048023800a008e2ab80238232008e036802381c6008e04180239592008e3b38488800f001c011c02b00470abc011c00900471acc011c03100470084011c08100472b74011c00500472b7c011c119004705b4011c0cb004702fc011c0d50047020c011cac900470984011c74b00471d9c011c7190047024c011c0af004701f4011c10700470e64011c3f900470394011cadb00472904011c1b10047079c00140078012001e07180079592001e02f80078ece001e56f80078116001e02480078056001e15780078d66001e01880078102001e56e8007800a001e06d8007800e008e0b280238196008e0338023815e008e244802387f2008e099802380ee008e56d802387b6008e061802385ee008e0a680239312008e083802388b6008e059802389be008e1a9802389fe008e01c8023809e008e011804b8096123202fcadf00bf00ac02fc2af00bf1094065404980120126010804993e614e2018cabb15bd00ae06e8ad480430084015c0dd15a900865698021854a008606e802182ca0b82009c81700d100464f98011957601a2004c0dd00130024008c01315a50026567800980120046018801183f600460248011819a004607b801193ea054a004c0dd00132b54004c07900130124004c01100132b24004c0e30013004c004cad300130464004c0bf00130594004cacb00130edc004c02100130024015cae7005703dc015c2af005728dc015c08301f50086024802180220086564802181c6008606e802195aa008603c802180260086569802182ca008608c8021817e00860b8802182ea00860bc802181ee0086010802b946e00ae35a802b856200ae3ee802b81f600ae3b1802b8e6a00aa009c1650745004603c8011959e004625c801180920046040801195ba00460bc801182e20046009801195be0046569801181ee004602f801182320046565801182ca00461db80118cb600462cb8011946e0046008807f835a01fe556807f82ca01fe06e807f95aa01fe024807f81ee01fe03c807f945a01fe2ea807f810603ea008c07900230124008cacf00230204008cadd00230374008cad5002312e4008c01300232b4c008c05f00232b2c008c3b700230464008c1650023) (ReplayFast.packedGroup 6 0x256049809580d602560b2806481272b9c049cad101272844049cab3012724a41e4409193e6011a047ca4d011f26ac541408d81c604d2041c06b010500ae22d802b802a2b72008c011005500de01b802a810f0284015400781ba001a042c4610055020609c802a80ff03741d1407d81ba02aa03dc08d005501e606e82e2804b0374012400b81ba002a03bc0dd09a901d606e860680e7192c015407181ba122a036c10b005501ae2cd802a80cb0374170406381ba1a2a030c11f0055017e08b802a80bb0aa4015405183da00aa027c16b005501360af802a80830a94015403d855e00aa01cc0dd05c1009e1d4802a803b07bc0154015802a00764de801d8d6e0076074801d827e0076015801d95be047a00ac061002b2b7c00ac04f002b2b4400ac05f002b284400ac039002b012400ac92f002b00ac00ac04d002b013c00acad1002b018400acacb002b008c00ac9f5002b009c00ac015003b042c3864015805600560858015809a0056027801595a2005600e801580c2005656f8015826200565088015809200565658015804600564fa8015802a00f6013803d93e600f6478803d95b600f603b803d81d200f62dc803d807a0106028804195920106078804186060106180804181720106063804186de010644c80418082017602e8063864e018e04c806382ca0422028cadf00a32b2c028c0c1069900e6015803995be00e601b8aca802b284400ac0e9002b2b3c00acacb002b1acc00ac9f3002b00e400ac123002b008c00ac043002b0fec00acac9002b10e400ac973002b014400ac077002b03b400acadb002b016400ac0c5002b021c00ac8750029017e015805f95be017e573805f8552017a030cabb15bd017e08b802a80b72844021404f81ba013e0b283a2809b0374026c02b009b07bc055404b94220122001c003148d01260018a40808f000c51f40458006290a021c003148901060538ace807f0184387403b80762b3a007c0d7001d00f602d8aca80771acc1c1403982e602f2018c8e1006303b4018c101009900be01780318d7a00c6015864a805f033c017c165005f01cc3a5400d95660036001800d959e003600680ee8047000c3cc4001805600060b2800184b200060488000803f00ac00fc2af003f166c00fcab3003f07dc00fcad3003f080c00fc425003f0b4400fc1ef003f007c011c023005f02fc017c21b005f00c4017c6a7005f1c84017c719005f0e64017c02f159500c632b802a804700ac011c1f70047166c011cab300470abc011c24100471094011c2d10047007c011c02300630914018402f805600be157802f8b3600be0fb802f95a600be101802f818200be10c802f842a00be564802f8f6e00be093802f81c600be536802f8e9600be208802f804200be069802f801e00be078802f878e00be05b802f805e0efa011c203004723ac011c25900470084011cac9004729b4093401f81ba007e015801f9566007e0fb801f8406007e011801f803e0082018c731006300ac018c0dd00632b6c018cad1006307dc018cad300630b84018c60900632b9c018cab30063166c018c20300632944018c021006327c4018cab30063000c018c79d00630374018c02b00630b84018c59b006307dc018c2030063007c018c0ad006326ec0fe402d9576040a015c0dd15a9008e4f8814080070594001400f91d6003e4fb800e80432b4c010c12f08210046212801183de00464dd801193561932001c1490007181c001cadf00072aec001c02300070044001c00300430524010cad500432b7c010c02100572b4c015c08f00570e8c015c48b00570b84015cad100572b9c015c59b0057135c015c02b005b00c4016c9f5005b28e4016c02d00731b6c01cc6d70073054c01cc03b007309e401cc039004900ee56f803b81e600ee06f803b81c600ee074803b821e00ee565803b959200ee56e803b87a6196a01cc4d70073166c01cc11b007305ec01cc1ad00e900c60018031829200c656a8031802200c60118031804200c65698031811e00c61d18031891600c61708031805600c626b803195be00c6525803184b200c6564803181c600c60098031811203ca015c4d70057166c015cae700572b7c015c06300570324015c0ed0057292c015c02b006327c4029402b95a200ae525802b93ea00ae534802a805b0514386402b80e2051a010c02b00430044010c00300430524010cad500432b7c010c2e100431fdc010c59b00430084016c069005b007c016c9f5005b27c4016c12f005b1d4c0a94021800600862588021804200b63db8aca804300b4010c003004300ac010c01100430524010cad500430e8c010c5ab00430b84010c59b004312c4010c7f700432b9c010ca5100430084018c0310073104401cc0cf0073052401ccad500730b8401cc0850e8100c610180318fd2054a010c6a700431d2c010c2030043038c010402d800600b6258802d8b5600b6011802c805f106c017c043005f0304017c6a7005f2b24017c0f1005f160c38f402d8e1a00b63db8aca8057008c015c0110057000c015cacb005700ac016c02d005f03f4017c2b1005f2b24017c5ab005f1c34017c24d005f01ac017c409005f000c017c203005f016c017cad1005f01a4017ca2d005f27c4017c69f005f0444017c0a3005f1874017c6150ac100b62d5802d95a200b636e802d8082))) (q (q (ReplayFast.packedGroup 5 0x6036800182ca000656f80019596000603b8001800e000600080098f6e0026386800995760022000c00100172b7c005cabb0bc1001e003800b80e2002e569800b95be002e470800b91d6002e12c800b9592002e009800b81c6002e046800b81120462004c0010013001c004c00b00132b44004c6dd001300e4004c06b001301c4004cad30013011c004c049001329ac004ca1900131efc004c1fd00130024208400195be00060078001957600060348001959600064f78001946a00060b2800180360006569800182520006000801f8d4a007e002801f94b2007e058801f84f6007e568801f8dde007e07a801f8742187a00dc165003701c4003400f95be003e003800f801e006e568801b807a017a007c007001f0594007c071001f2b7c007cabb001f01a4007c9f1001f003c00dc01b003f286400fc121003f285c00fc9ef003f04dc00fc6a5003f0e1400fc3c7003f00a400fca69003f020c3a4401b8036007e565801f95be00da00dc04900372e1c022400f95a6003e003800f80ba0262003cae7000f001c007c585001f2b7c007cab3001f0094007cadf001f2b2c007c037001f2b7c007c00f00372b9c00dcab30037006c00fc023003f2b4400fc01f004301ec569401f95be007e573801f9566007e00d801f8046007e568801f800a007e0008aca803729ac003400f95ce003e003800f95be003e535800f94a2003e02d8ad2800f2b7c003cae7000f2acc003c007001f05dc007c16f001f05d4007c053001f01ac007c16500c9001e00d80078042001e03e800795ce001e559800795a6001e0b2800781be001e07880079596001e036800780ea001e031800780ca001e01b800780e6001e025800795a2001e0028007803e001e11180078066001e003800f9592003e071800f8256003e093800f801e00be130802f881600be3a5802f81e600be05b802f8e2a00be08a802f8fd200be2c18112800f006c003cacb000f2b9c003cab3000f01f4003c037000f0244003c165000f018c003c065000f012c003cad1000f007c003c033000f2b4c003c0c1000f0dc4003c02f000f27d4003c00700af1c6402bca0d00af1eb4037402180360086569802182e600860bc8021811a0086564802195ce0086559802180e6008613f8021824a008601080578e76015e02b8a8280fb2b4c03ecacb00fb2b9c03ec00100fb001403ecad100fb2064049401b95be006e04a801b9596006e573801b80b6006e04d801b9422006e559801b8092006e4fa801b8f6e006e00d807d884a01f204dcad10137010404dc16500c9016e573805b9566016e02d809b80f62b4204ac0950137010404cc16500c9) (ReplayFast.packedGroup 4 0xdc001c01d0007002c001cae700070174001c509000701e4001cabb00071094001c00d0007011c001c003001f03b4007c03b0031003600d800d800a0036014800d92fe00364b9809680170124005c001001700b4005cacb001700bc005cac900170164005c01500172b74005c2eb00170034005c0eb00170ffc005c315001700ac005400d80920036559800d801a003e011801880170124005c0370017006c005c43900172614005c399001707d4005c0db04c1001e02480078036001e0028007806e001e00e80078012001e4c28007958a001e3868007808e001e001800781da001e3df8018800b0094024400195a6000600f8001800e0006573800180920006007800195be000600d8001801600065688001800a00061118001956600060008021941e010a00fc027003f007c01040078092001e003803180162b42003c03d000f2b7c02f40018002001e0188006809327cc003402d805a001a022c0010d110036000800c8077000401dc087000d00e60428006806f00040774033800204b2017c001024500a60338006804f280c003402580021a72010c0010591007e0708006803b0364003401b8d66001a009c027000d003e003800f8002003e06c809c8017000401d400995be002600e8060800f2b3c000c001000f2b7c003cacb006d)) (q (ReplayFast.packedGroup 3 0x260088038800f2b7c02f4005800200160b2807e80072b6c001cadf00070004001c049000700b4001c01500072b2c001cadd000700bc001cac900070bac001c0590007001c001c36f0007000c002c049000b0004002c02b000b006c002c005001300a4004c02f00132b24004c037001302fc004c01500132b74004cacb00130024005c03300170544005c15500172b44005c041001701fc005c0810017013c005c04d00171094005c0510017004c005c03f00171d2c005c43900170ffc005c0f90017022c005c4a900170994005c03500170d5c005c0550017005c22140078eca001a001c00100070124001c02d0007) (q (ReplayFast.packedGroup 1 0xe02480038006001600d8005800a001e56880078066001e022800795be001e003800980ba00265738009955a002604780098cce0026030800981b6) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000010000000110022020100000100020001000000001100100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000010000000110022020100000100020001000000001100100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000010000000110022020100000100020001000000001100100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 56, 60, 96, 113, 128, 152, 161, 169, 173, 184, 188, 220, 249, 253] 0x2200000010000000110022020100000100020001000000001100100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

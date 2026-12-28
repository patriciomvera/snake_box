import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1e43a855) (leaf 0xf35df258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3785f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7e8fb)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b1360)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f21e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e25c49817) (leaf 0x13c848))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xd3da0246)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a464869)) (.fork (leaf 0x1922a444885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbad6e238)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4788e1)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xe75c7250)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 3 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13225c0c817)) (.fork (leaf 0x15229c52889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e47b879)) (.fork (leaf 0x13225442815) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xce595242)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12a23444885) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb55632c4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4681d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe0dba24c)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c50861)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d232454889)) (.fork (leaf 0x15a2ac5288d) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1161fb)) (.fork (leaf 0x1b22644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xeddd4254)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 8 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ea1f43a835) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a29442825) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xcad8e240)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x11519b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xdedb624c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x116a2b)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1422644b889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623c4688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215424819) (leaf 0xbdd742e6)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xeadce252)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 16 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3746685d)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xa213424845)) (.fork (leaf 0x1d22a452829) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2023e46c879)) (.fork (leaf 0x16e2644b893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xd1d9c244)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12e23c44887) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xb8569236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc788c1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xe3dc024e)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1c236450861)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12581a)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc3d8023c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xf0dda256)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a452885) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x120890)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe218428849) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc49833))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x17626c4981b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2ac5188b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd4da2342)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1922a44c889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc571238)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x42004)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xe8dca252)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 16 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe21a418829)) (.fork (leaf 0x15229c44829) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d474879)) (.fork (leaf 0x13a25442815) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x122894)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b806)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xe1dbc24e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1c237450861)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1c23745089d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x2023f47d87d)) (.fork (leaf 0x1b22844c819) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd95ab248)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x15a2344280d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc1d7c23c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12b8a6)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 14 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1e43b857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2a453887) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xb3d60234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a25446885)) (.fork (leaf 0x1762ac5182b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13225c44819) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x124898)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x19a23445885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xbed7623a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc3)) (.fork (leaf 0x1c22844c891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xec5d1254)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 1 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1f21e43b875) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf21a42c849)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd2d9e244)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1922a444887) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb9d6c2d6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xe5dc4250)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4708dd)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xdb5af35c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1a625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xc4d82302)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3205404805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf1ddc256)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 9 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2a452885) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x119882)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762744d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xdcdb2362)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e25c43817) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xd45a1340)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xbbd70238)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e4708c1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x129822)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1c628c31823)) (.fork (leaf 0x15229c52829) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xcf597242)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea15429845) (leaf 0xb65652c8)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12781e)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c2374688a1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1422744c895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19a27446885) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7f07e)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xeedd63aa)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 1 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3846e8db)) (.fork (leaf 0x108175) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19e23c2780f)) (.fork (leaf 0x15229c51827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcbd90240)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a804)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdf5b724c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1f43d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15229444885)) (.fork (leaf 0x1d62b45582b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b819) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1962ac4788b) (leaf 0x11662526c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x60040)) (.fork (leaf 0x1c23045089d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12a824)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc3a869) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x105145) (leaf 0xc216428849)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xd259d244)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13222443885) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb8d6a2d2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x128820)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1c234450861)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1a2334648c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f46e87d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xdadae24a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc458123c)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2a04c02803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf15db256)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 9 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 5 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1d432835) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xb1d5c2b6)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140850))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12689c)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d638c35863)) (.fork (leaf 0x1762b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd55a3344)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbcd722e2)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x4e01c)) (.fork (leaf 0x1c23045089f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xe9dcc252)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 10 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 16 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023e4748d9)) (.fork (leaf 0x1aa2d44a885) (leaf 0x128649276))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xd0d9a244)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10f617268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xb7567236)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe24e)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c236468861)) (.fork (leaf 0xfa1ec3685d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd9dac248)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0xf05d9256)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 2 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1322540c815)) (.fork (leaf 0x16e2a453827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xcd593242)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb45612c0)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe05b924c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1c237c68861)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x19a31446885)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x110a1f)) (.fork (leaf 0x1422644a889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xbfd7823a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x6604c)) (.fork (leaf 0x1c230450891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xecdd23a2)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f21e43b859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc21742884d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x123816)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0x19226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11c808)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f4788c1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x2023f47c8f5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a626c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6585308)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11221404805)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xf25dd3b8)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2a452825) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x119802)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xdcdb224a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xd45a1246)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a454869)) (.fork (leaf 0x15222442809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xbb56f238)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 3 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a4538a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1f23dc74879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xced96242)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18a25446885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb5d642c6)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe0dba372)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1181fb)) (.fork (leaf 0x1b22644a819) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd85a9350)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x114a27)) (.fork (leaf 0x15a27446885) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7c078)) (.fork (leaf 0x1c62cc528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xee5d5254)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 11 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a25449885) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xcb58f240)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xdedb636a)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13225444885)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b22844c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd65a5246)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xeb5cf252)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 10 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3744e85d)) (.fork (leaf 0x108177) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19231c24847)) (.fork (leaf 0x1d22a444829) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x13225c49817) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xd1d9c336)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14e25c47887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xb85692d0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xe45c124e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x20238468861)) (.fork (leaf 0xfa1d43685d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023f47a87d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12589a)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3d802fe)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1201c02803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xf0dda3b2)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 18 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2b452885) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225449885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc958b240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe218428811) (leaf 0xb155b2b4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12681c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd55a3246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x4c018)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xe95cb252)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 16 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xca13422805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453829) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d46c879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd0599244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c648a9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11b886)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x104e02262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x202384608a1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1b226444819) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd95ab354)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc257d23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c629c51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xefdd8256)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 11 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1a624c29813)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a2644a815) (leaf 0x124641274))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xccd92242)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb4561234)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6c861)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x15a29446885)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1b22644b819) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd75a7248)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xbf57723a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x64048)) (.fork (leaf 0x1c230450899) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0xecdd2254)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21dc34859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19a32c2684b)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xd2d9e33a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23c4748a9)) (.fork (leaf 0x15226444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba56d2d8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4788e1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4386)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x108609264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e4788e9)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xdbdb024a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1161f5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11e635468))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc5d84306)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x9211404805)) (.fork (leaf 0x15a29451885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xf1ddc3b6)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0xb21240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc3785f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0559232)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xdd5b324a)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23643c859)) (.fork (leaf 0x1762b4558a3) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c651278))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd4da2246)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1922a448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023c4708c1)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x1298a2)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 0 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc33837) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x15229c14827)) (.fork (leaf 0x1d22a453889) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1aa2744a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x122814)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d662ca)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1c237468861)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x131832))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1c236450899)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14226444819) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa352)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x19a2b446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x12b826)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 1 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121812)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11a884)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1c237c6e861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19231444885)) (.fork (leaf 0x1d62ec578ab) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x124818)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a23445885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xbe57523a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x43)) (.fork (leaf 0x1822844c891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12a8a4)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8db)) (.fork (leaf 0xf21dc3a859) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0xe21a428849)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xd259d338)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d2394648a9)) (.fork (leaf 0x15226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb956b2d4)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10616d) (leaf 0xe55c3250)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x20238450861)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a46c8c9)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4581300)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10a20c02803)) (.fork (leaf 0x15229451885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf15db3b4)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 15 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12223c0880f)) (.fork (leaf 0x1ca2b452885) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a25449885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xca58d240)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xde5b524c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151df)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23a43c869)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a819) (leaf 0x12d653278))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xd5da4246)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d638c658ab)) (.fork (leaf 0x1922a444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1422744c891) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xea5cd252)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 16 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3746689d)) (.fork (leaf 0x105177) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x15229444829) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023e474879)) (.fork (leaf 0x13225c49887) (leaf 0x128649490))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb7d68236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13a2544681d) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xe35bf24e)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023846c861)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x105603404))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd9dac356)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xf05d93b0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a453827) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xcdd94242)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4d622c2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe05b9370)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x2023846f861)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1b23244c889)) (.fork (leaf 0x1131ab) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1141fb)) (.fork (leaf 0x1b22844c895) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd7da834e)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf216424819) (leaf 0xc057923a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73)) (.fork (leaf 0x1c629c528a3) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xed5d3254)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 11 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xf21d434859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe21b42884d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x123896)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x13222442809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11c888)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f4708c1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14585a))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xe6dc6250)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7c8f7)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a26c4981b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc6d8630a)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3a05406805)) (.fork (leaf 0x15a2a452885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12c828)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2c14dcb8d05370a6c151cb3105472d44151c29f05472e0c150cb710543288c5b9429f96ae2da214dcb8d05372e2c14dcb270537287c5944019852e006600c8b36852f0a5c14dc29d16410a5e14b829b85322c4214bc295052f0a5c580401784ae005a14ac257052b0a54577425784ae0a6e12c8ada84af095c14dc01b05370a4c14dcac505372b1c14dcabd05372afc14dcaaf05372a6c14dca95053727f454b4017802e0a6e14a829b852e0a6e00c829b853a0a6e14c829b97120a6e5ab829b96d20a6e5c3829b96e60a6e5b8829b95de0a6e580829b96220a6e590829b966e0a6e5a8829b96620a6e599829b964e0a6e594829b963e0a6e587829b95fe0a6e576829b95ca0a6e573829b81da0a6e2cc89cc8033006414dc29d1645006600c829b85322c4a00cc297003300645814297852a0a5e14f8af2852b0a5414bc25915b90a5612b829585362b2a12bc01b04af0a5c558401b9552006e12b8aaa802f005c00dcb6d16ad005e00d8017853e005e00c8017853a005e14c801784b2005e14b801796a6005e5aa8017967a005e59f8017852a005e56e801795e6005e58180179626005e5918017966a005e59b80179652005e59080179622005e580801795de005e56d8017802e0a8655882a1958a0a8655f82a18a96272a00bcaa9002f005c555429585360a5614b829595920a565658295957e0a56558829581762aaa00dc29500370a7400dc2990037006400dc29f0037096400dc29b00370a5c00dc29300372ce400dcb3b00372c9c00dcb2300372c4c00dcb0300372bc400dcaf300372b9400dcadd00372b2400dcacb00372af400dcab30037006c150ca9515350a7e12c829f853e2b7a12ccad304b3096456a4295853a0a5614a8b24853b2c5c14ec00316310a5614c8295852a2c5214ccb070533096c584429580320a5614a8b0480330a8c00cc29f00332bd400ccaf700332b9400ccadf00332b4c00cc01915a90a5614a829985462be214ac299052b0a545714299853a0a6614c8ad0853b0a8414ec29d15750a8615282a185422a9a152ce71054b39bc54942a3852a0a8e14f8ae0852b0a6414ac295159d0a6614e829985322ae214ec2a1053b0a7455242a19cde0a867368a90853f0a5414fc29b15990a5614c8295852a2ada14cc29d05330a64551429d9cda0a767358a8e85370a5414dc29715690a5614c8295852a2a8214cce6b053339a45464297852a0a5e1498a9e852b39a414ace6715150a4e73382939cca2a22148ce2d0523277c714400b80163452147c00b1a250a1e0058d10850b002c687427b8016343213ccd0b0017275c68440098012002e526800a84d70024135ca4b0015001e00480079492002a002c005000f29140034267800a099e521800684c70014131ca41000d09860048261944a002a001c0050007286c00340018002000e50a800284bf000412fca1300050976000825d9422000a12dc00104b7283c001425980020966505800284af000412bca05000509264f0824993b227c2122c9df048b275c4f7424393b2090e4f089ec846f275c11bc9df13d508ce467800a8443233400542079196002a102c8c900150806462800a83ff227c00541f9913a002a0fbc89b0015079e44c800a83cb225400541e19126002a0eac8910015074e447800a83a3222c00541cd9112002a0e2c885001506d600581b590fe00220d9c00b036721f400441b1801606c643d8008835f204400341ad901e001a0d5c80d000d06a64058006834f202400341a1900e001a0cfc803000d06063e9800682d31f4400341638f9a001a0b0c7c9000d057e3e2800682af1f0400341558f7a001a0a9c7bb000d05463dc8006829f1edc003414d8f66001a0a4c00702931ec40024147800e051e3d78004828b001c0a2c7ad0009050600381418f56001209ec007027b1ea40024139800e04e63d38004826f1e1400141178f06000a089c781000504463388002821f17bc005410d8bda002a085c5eb001504262f4800a820f179c00541058bc6002a081c5e1001504062ef800a81e3171400140d98b86000a06bc505000d0356281800681a7140400340d189fe001a067c4fd000d033627d8006819713dc00340c989ea001a063c4f10005031626a80028187134400140bf8966000a05dc4b1000502e61d28008816f0e8c00440b587420022059c39f001102c61ce8008815f0e6c00440ad87320022055c397001102a61bc8008813b0dd4004409b86e6002204cc3710011025e1b78008812b0da4004409386c60022048c35d0011023e1ad8008810f0024043c3570015021617a800481070bcc002408185e2001203fc2ef000901f6176800480f70bac002407985ca001203bc2bb000901d615c800480e70ad4002407185660012037c2b1000901b6157800480d70ab4002406985560012033c2a900090186151800480bf0a84002405d853e001202dc29d0009016614d800480ab001402ac299000d014e0028053852e001a028c00500a30a54003404f800a013e1498006809b0014026c28f000d012e0898008809304440044047821e0022022c10d001101060858008807b0424004403b8206000201cc081000900de03f8004806b01f4002403380f20012018c077000900be03a8004804f01cc002401f80e2001200ec001003b01a4001401980a6000200bc0310001) (ReplayFast.packedGroup 6 0x1c1b343c1878211a61dc824488c31bcc39444598dca274a0e0c1c113a1115e33189ce889b100c0c8425384a6276a209c9e508271254209c413089b0f0412240eb8b0a03ae07589d2888b22fc222c8c3088b11144ed444b93aa112e2e8872088930ff4224ca2907f1111e141834a888b0a04128c25113b510fe33189ce849f22fc127c8c3049f093c4ed443b86aa10ee49a843b83aa10ee45682488873275421cc9af086b1bec394406b93ca01ae033806b80d6126215cc9b9057104ce30e813382662742219c5d10e4110be40a842f903e090a216c16d033510ae6df842b800a3702212c4bb084b17dc31f44238bb61c8220ec1ed042d105610589d488271254209c0b10931102e1d9826c87df208c4bc43e790360f9e415824287c723a41f1c8290f850f260c083c98a760f260b183c993a20f260f683c3933a27921dec64704910eb63fa83a4874f24e41d3ca7f12690e963fd83a590020e964ed83a185120d1a0d4c1e90353078c0d4c1eb035306a41d0c8b50741026e04d8244874327941d0c9d1074324041d0c9a3074323ac1d0c94107430e841d2c3a513950e864f283a1928a0e864ce83a1833e26121acc7d9074106a60f581a983c606a60f481a993ca06a64d181a993a206a648081a9875a06a61e181a983520d665278359917e0d661d3835993b60d664a18359877a267a0d4c9e5035327440d4c90103530d640d4c9a3035323ac0d4c941035306a41e4c249079327941e4c9a3079327441e4c9010793250c1e4c99f0793234c1e4c8dd07930eec1e4c9db07931fec4e541a993ca06a64d181a991d606a64e881a9920206a64a081a98c3606a636381a98cee06a60d483c991ae0f2647083c987760f264ed83c987c60f263f583c887c727941f1c94507c726741f1c19f13090eee1c583ba874327941d0c9a307431f9c1d041a993a206a64f281a9920206a64d181a991d606a64a081a9933206a64cf81a983520f8e1d289ca879327941e4c9a3079323ac1e4c9d1079324041e4c24307930f8c1e4c9410793074c1e4c1e107930f244cc43e393ca0f8e4e883e382c20f8e0af83e38d820f8e0f3899887c302bc1f0c0b507f50f6e1a683db947a0d221eac8d707ab23841eac38d07a70fec1e9ca3f07ed0f2e0b183cb8192090a1e4c9d107931b1c1e4c6c1079319dc1e3c16304850f0e0b383c393ca0f0e4d183c393a20f0e48083c386b20f0e1e183c7874e0f1e12483c78c360f164e783c58bfa18f21e1c9e50787250c1e1c3c3133d0eb64f283ad93460eb647583ad93a20eb648083ad927a0eb61d683c5933e0f161d383c3840a0f0e4e783c38bfa19aa1dfc83704850ef646983bd91ba0eee14483f6875b27441d6c901075b23ac1d6c9a3075b24f41d6c943074f0d641d3c8a904910e964e883a58fde0e963f083a584860e9633b83a58a621b121d1c61b04910e8612183a1906e0e7e4a2899c873b22a41cec8b504910e6e0f1839b83fa0b121ccc6490733194c124439793aa0e5e0b3820a872b12b44e4438f92160e3e481838f93a20e3e21589e487130e341c4c38f0703132431a4379868e0dde187837786120dde4e6837589d627721b9c60d06e717e4124437191d626021b7c40306df10244c0436d8c020db62f9824886d713241b5c63706d718d41b5c10106d71804124436986160d2a1b2c45706cb255c4f24363893627921b0c26b04890d7e165835f857e08da1aec51d0ad90d6e24c89e486b327441acc61306b319d436343578e4227521aac93b06ab29ec49c425584aa276a1a9c9d506a7059c10943459cc639ca000c0011b150d0e0008d88868300046c343398002361212fc25f18ad0cce12f8c548663097c629432f84be3142196c25f189d0cae12f8c4c802f005c5f2429b85362f42188c29b179d0c3614d8bcc85eb0a6c5e542f385362f2212ec25d17610bc612e8bae85df09745d642ed84ba2eaa175c25d1751006600c8b9e85d300645ce4297852e2e02173c29716fd0a5614a8b4885cb0a545a342a985522cb2171c2a916550a7614e8b1c85c30a7458d429985322c3216fc2991615095e12b8afc85470a8c57542dd85462ba212cc25915b10b6e12c8ad68037006c55742d780362ab2149c29315390b4e1498a9a85a3399454342cd93c2256a163c9e10d1908c64eb8230858b1ca44ea402d805a27220dfc1bf13a10b060f181be8577028c15dc09f057715b415dc4bd13910ae64758934856f240449b42b584222752159c3470567019c1a542b18c2a0ac630f8248855f276c157c21d055f09fc12542ad904e25e2155c8eb055723b40cb42a5928e25f214fc3bf053f0f1c12240019b0200060008d8284bf312412fc25f1895006614b8019970a006600c829e852f0a5414bc2970549006614b801980322d4214ac2a9052b0a545974297852a0a5e14b8b3285532c9c154cb290147028c154c9cd0553146c4e540a381460aa64e482a98a42272a152cb4d054b2d945ab4295852a0a9614e8b1e852b0a54152c299161d0a5612b8295852a2bfa12bc2a304af095c57642a395ca0a8e573806580ca0a8e4e682a389da273a032c06505472724151c4e9139d005e14d8017802e2f4a14dcbc5053709845e34017802e0a6e5da8bc2802f097400bc017176509765d2825d84ba2e9a00bc01705370a5c14dc01905372e8414dcba30537)) (q (ReplayFast.packedGroup 6 0xd4e032877a8257193c095c9d302570814095c22102570c8c095c321025701cc095c5df02571704095c9e5025729bc095c9d1025707f4095c12b06a70d4c25cc36f0973027c25cc16d032d0d4e2fe8578825729bc095c9d102570d4c095c12b09711ae62fe86628d4f083c4ea46a384661a8e14186a3851a1a8e4ee86a3939e1a8e27586a3905e1712348c9d50d23059c3484679800a090a0b4c169048505f633c817d82fa274234fc2cb0d3f0cfc34fc2bf0d3f0a2434fc9db0d3f0a0c34fc28d0d3f08cc34fc69f0d472734351c9cf0d47193c351c9d30d4715ac30a469f85061a7e4ee869f8d3e1a8e27589ce8d3f0a0c34fc9dd0d3f0a3434fc2330d3f20bc2e24615939a18564ee861581ee185607c861580ca18564ff86148d3b396c72e46999c6e1a661c78e388d2b20bc4be41dd83ba274a349c037046d15c62b889ca8bcf27242f3c4af0bcf15c42f3c0d10bcd1a4610589d48d1b1894346c2d9126919f618f867d8d1219f6052867c8d130644344c19b0d13103c344c171046d19f6045867d8bda19f611b867d863e170233dc08b0cf703e433dc037032519de4e88677923219de2a986c48c7718ec4f2453d967a14f629e8b3e812b0fe404ac09507e919c605382a68c3b2f9c30ec61d17d1197e30c89e887270e4c32fc8c113b519764ff80f68caf277432bc7790caf29d43bb465385f6194e18382368c930c8c2fc44a5894a2722322c1e90c8b078c322c1eb0c8b2794322c9d10c77240431542a3871e18aa126c24d054727ec12a425984b20a8a31cc177032518ae4cf89e48c4b0b541a342419a2e09063a38d18847334a411ccd2b047308e4120c24113cd18563bd86158e662722309c9cd0c27274c309c56b0c27181c309c45d03ad18360b6819a8c0f2734303c56b0c0d18264e68609859218262f08607846e181e04580f88c0b17dc302c2f90c0b0c14302c58f0c0b08dc2fcc2bd069117de1a585f7868e17de164858e8bbb17742e245f1851217c62f083468bdf274c2f7c56b0bdf08dc2f7c17703ad17b604585ed814a163a2f5c9cd0bd713d42f5c0f70bd702942b545e98a62179e29d82428bcb018c2f1c09f09e9178615e85e1859215aa2efc9a113c9170e2e189ce8bbb27742eeca5d0ef9170e32785c393a6170e2e185dd8bb6272a2e1c8610b8721dc2e1c2050b8708842e1c9d50b87170c10845cd93ca173648089a08b8b1de44ee45c383d2170e0f585c1933627922dec4f50b47027c4e4456f939a15be045856f81be03e22aec56f1395156e2ae855a8b43028c2d0c09f0b43272c2d0c5410b3b17444e644c18bfe1306260863484e32774138c2710b3b280413b45978de6165e37d859793a6165e0b689d086eb0ecc1bac3750cc516460538591811a163e18e858f864208da2c6c6c713a115ee10b87288af313242bcc8bf0c690e261c583898712276a2bac30f01f115ae06e856b81c608da2b4c7f50ad30e3c49d45678f2e159e45188e4825f04bc2b3c1290489158e0b681988abf1d842afc76713d115760fe855d8dea274a101c5d104070c3c27a41f583ea080e101855d93aa156e37e89d086e3251c1b8c9a306e115664ea855983da08322aac20b13a9153e4de8978825b0bdc096c31d069d03ae07480eb81d608da095c12b025b04b44f344a79392129e25784a794ae129a2a3c9cd0a8f018c07a426d84da2772054c9c9015300a4054c25101530124054c0a90489151609a82448a8716f44e645419396150626485418ff615b225ac4b513a111964a4846588ca2792296c52b0a5b27ec016452b939214ae013852b806a009207ec0fd1399141e2bb89ca80b30164283452980c214a603d8529804e08da293c7fd09ed1496190835a837b06f44e845218bfa273a28dc9d10a3700bc28dc01f0379144e4e785118bfa198a287c1db13a5141e4ee8507845209b2282c0650965140e25d86348a032794280c9af0a032404280c6fb133d13fe4ee84ff84fe13f610e826c84df2774137c26f09fb28f413944fb93ca13ee0f684fb88360d6a27cc9cd09f316ec27cca590b7113de45c893489eb03cc4e644f193ba13c6103877c89df2744277c67309df1c1c36344ed83da13b60f184ed83de13b64f284ed93a613b64a3899e89d32794274c94709d31bcc274c9a9133d092e12589da89bf273426fc5bb09bf298c2de44d991ae13664698248837706ec4e844d591ba1356470824889a707a410943a38c260e8a268c4db09a3137c4f444cf939e133e2758662899b2754266c9c70e41131e39984a4898707a410844bf85020fd21e2c167078912e61c784b9920212e637f81b8896b19cc4e944b38cc6273a0dcc1b913a112c64d582b6895b26b415b44a9935a12a64e084a993ca12a61e083fc894720bc4bc4493892636ba250c4931b61126e2498db2892312446ff44998b0616e2249cdab0927099c6d644919bf212461358dfa89172744245c1ed037112264e78489875e122612284898cca122613583bd8c9e0ef223cc9d108f307b423c448783da121e4e8848783da121e0f4848783ea121e4e984878ce61b12215c42b1b8512162158dc488ff10ac6e343299ba60ca61948dd488fb385c23ec3cd1c3111e620d81b888e726e4239c469126911b618282a688d323ac234c8ed0321055e4e681578b6a055e2dc815782ae11a6065824286cf) (ReplayFast.packedGroup 6 0x1ffc4e54781917618d23a6c9cf0e9b1c1c3a6c6670e9b040c3a645bd939a16f603285bd89ce16f23b6c0a30ed91dfe40e85e88efb12ec4e4477b898a1dee25b89e88aef272c2bbc6370aef1abc2bb4779920227923b6c69b0edb049c0c841e783ce09223b4c1ed13c90b0616089d08ec30a243b0476783c6084a3b1c8bb0ec7230c1fa476188e21d864e587618fea1d8640083468a17046428541eb83c607ae0f5876193ca1d864e88761920226723afc6350ebf18fc3afc8a90ebf041c1244753924e18d23a8c58308b11d3610282488e9727943a5c45513a51d16067874581a61162362c9d10d8b1a0c362c5310d891d0e4e787438bfe1d0e27187068e730194383472f811608da395c57d0e57160c121472980ca1ca6271872989d61ca627f89c88e4b07bc392c70f13a11c7e4e8871f84921c7e1d1871f8d0e1b1a386c6030e1b17f40c847078cc6273a37fc9cf0dff191c33546fd8a3217a22b7c9cb0adf15b42b7c5770adf1f842b7c7ef0adf033c12142e9939a0ba62b782e981f2039e073823685a705b4169c17905a72744169c90105370e8c36342938b1e279212ecb5716c1005e00b80198536006600c825d976a2f0200dc01b04bb0a4c12ec2d104bb2a1412eca8304bb0b4c12eca9504bb27dc54b401984ba006600c82e985ce0ba65b982e996e20ba617486fd97161bf65118b8c8deb1bd437ec9d30dfb1bf437fc9d50dff338c37fc1eb19c11bd637a86ff93ca1bfe67186ff8e1a338237ecce30dfb156c67046f599c61bd60fa8ce08dcb3684372c2631b451b6e36d86e5939a1b966e586e58626372236dcdcb0db720cc6e446bf9be21afe0038df28d73380c35cc3931c011a8e70486a38012382a30ace490c2b392c30ac6150d3f25444e946159c9618562328e488bc738bc2f1c8ed1c6117760b68196898322fc26045cd861e1736189897c86ff09141bfc3c106ff0dfc1fb450b82ea064a25cc50b04850d4e1e0836281e72734079c0f701e703cc1a9ca1906a70d1c1a9c34b06a70acc1a9c05d067f020411b403b851a00ee141803b851200ee01d833f8bba272201dc03b067f0d4c19fc289067f276c19fc7fd067f0cfc25cc8bf12690cfe19f84b98972173614185cd93ba173611085cd9302173634a85cd939a173604f84688a230e3c288c90106b50cfe1a9833f867e144628885cd939a173604f85cd824e173607985cd80ca10fa2e1cd170b871cd468c4511846614461468511850614464e7851193ba14462758511905e171225cc9770a210d4e141835385120d4e4ed835386a612e607684b9844212e64ee84b98d2a12e620884b9807612e645f84b9926a12e63fd89ca881317f431a4353939a0d4e076835385120d4e4ed835385060d4e14683538b860d4e102835384660d4e110835391da0d4e288835393020d4e204835386260d4e30a8353881e0d4e1a6835381020d4e2c78353846e0d4e191835380e60d4e03883538b820d4e2e68353939e0d4e4e883538c9e0d4e4e9835382da0d4e0fe81bc81db0a24076c9db01db0a0c076c9dd01db0a34076c5c301db0814076c23301db0884076c0ed06a70d4c25cc511097312e42f1c9cd0bc70c4c2f1c34d0bc718542f1c0810bc717742f1c9c90bc7027c2f1c0f30bc7273c2f1c0650bc7193c2f1c77b0bc7274c2f1c7350bc7178c34fc72f0d3f19c434fc9d10d3f163c34fc2370d3f0c8c2e645e3813e178e0b681968bbb276c2eec2330bbb04ac4e744b989721446141851193ba144614685118466144611085118b8a14462ee851192fa14460328511939214464e7851189d614461bb85118bc6273225cc283097320bc4ee435385060d4e4ee835386a612e64178409939a10261898409880210264e984098c9e273a200c0550803014c200c04f0c0d0d4e141835393ba0d4e146835384660d4e11083538b8a0d4e2ee835392fa0d4e032835393920d4e0468353939e0d4e275835386ee0d4e07989cc836f27440dbc073036f01c40db420f841e2752076c22101db0a0c076c9dd01db23ac076c98501db20bc076c83101db03b41a9c4f506a701941a9c6b9139d03b611980ed851a03b614180ed851203b64ed80ed939a03b64e780ed825603b604f89c88077170c01dc22100771a7c01dc6a30077273401dc03b01db25f4076c31301db03b41a6428b8bfa0e2213ec6c513a108be28889ce81db2734076c22101db25f4076c31301db2604076c40901db0a0c076c9dd01db20a4076c28901db276c076c28d01db0814076c23301db1854076c22f01db0194076c0ed04fb1dec13ec9cf04fb1cd413ec64f04fb0a9c13ec9d304fb15ac13ec32304fb0c8413ec5df123508be119822f851a08be141822f851208be4ed822f939a08be110822f92fa08be189822f89ea08be4e7822f825608be04f89c882572774095c7330257139c3bd40e1846e0386038844e80770a2401dc9db00770a0c01dc9dd00770a3401dc233007700ec070c9c901c31ccc070c77b01c3139c4e7403b939600ee119803b851a00ee141803b851200ee4ed803b8d4600ee4e6803b861e00ee30a803b8d3e00ee2e1803b869a00ee145803b84fa00ee117803b807603864e980e18c9e273a01dc03b01c32734070c0e1025715ac095c12b139d08be4e6822f93ba08be131822f880208be050822f854e08be27a822f845e))) (q (q (ReplayFast.packedGroup 6 0x10c411a425d84ba0a5a3e6c25d16f51f1612e87cc85cb0b943e2425984b22dda12bc25716ed1f3612c8b7c8f8b095c5be429584ae0a5230ac6151ca90a4670e8290890b121470a47bd8f7a385223fc47f0f891eee3dd87c48f9711fc6ee40019ad600023dccd6b0f711f266b487b88f8f34fc6a947a79a7e3552005c00b1a4d0cc63d383308f5f1e9c3d747a58f4a1eba3dfcc771919126e63b8c8e84bf30bc12f4017802e3052178c01718250b9e17382f0852f0a5c24d425984b22d7212bc25716b90b4654b82d089232a5c248442b88561efa3e2c42b1bbd1f062158dd886670ccc6eb47bf8666376a12bc2571685097612b825c84b3095c12c46159c8a1852148ce25052112166f584848f7b37a4242447f9b3211fa3ddcd9708fd00066bf80008f7335f400043439af60d0a3dbcd7906850d066bb83408f6b35d41a043399ae60ce23d9cd7106711ec63d88d2e84f309e468f47b184f2346a005cd0500150a3e680828e850f33f4143428599f20a1213dc7b104f50a6667a827a84f30a6413c47b1853233da198ccd106611ebe6678330865f333419747ad99960cba196ccc906591eae663832c8657331419547a999860caa179c7a905e50bae65f82f285330a6417547a9853233023d3cca90f611e9665387b08f3f32943d9479d99461eca3cccca10f691e5664f87b48f0732743e446f599361f22372c6e50f950b8e64b87ca85330a6417146e599320a6614c8c7a8db731fc14cc29918d51afe14c8c6e84bf311c12f42e1988a0b8235ccc4305c10b7e62082de8d4730fc16f42dd987a0b7234fcc3b05b90b6e34f82da85af30dc16d429985320b5a34fcc3905330a6460d4699983e0a6614c8c008cab301414cc29917d5178e5f7829985322f62250c29917b90c465df8310861b2ef418642f589420bd2154cbb905e90a6614c82a889430a645dd42f197360bc224dcb9905e10bbe5cb82ee89272e5417742ed89260bb214ecb9105d90a6614c829c89272e4c14cc29916e90a5614c8b7884bb0a5412e42e585ca097214ccb5b05330a645a0425985322d1200dc01b04b10d16730834485a32a0c1684491950a0b42148c65505230a442f144858d46121635c8485892212166f786be88ff11fc3cc442b88561e72199c3330db511fe24d847e8857124c2424333866610aa24dc49b1b79124e2498dba86670ccc6dc449b8d3e126a249c69909410cce19984928d3f367c3cf46999b3a1e92199cd9b0dc909e6679827886631eac34c432f8f5a1e9a196c7af0f510cae3e087bc85e71f1437a42eb8f760bae65e87be85c732543e3425f84be1e52170c3330f6d0b7e19887b885bb0cbc3e642db865a1f3a16bc7d105af30d419542a9976e0bca14ecb8f05d5095e12b82a885330a64171425784ae0a7214cc2d705c1095e12b829885af0b7c16bcafb05af0b7416bcac105b50b4616b82d185a22a62232c4650d3d0b6616c87838f06276a33ec3230cf9179e2f389ca8af715ec1094609857a1822244c3a9091115d62ba89cc8fdb0ecc3f6480f8992272a338c2630ce116f627585bc901b17f44e741eb83d207aa405c4c91395108e21189d488db098c23643e384c60f8a404c4c313a9077e0ef89d283b307644e94495892a2792374c6e913a51c9e39389d48cd719ac4e746698cd2273a332c665139d199e33389ce8e471c8c4ea46e18dc2274a371c6e313a509ce13989dc900f26644f24805932e27922ddc5bb139900a601489c8804b00944e446c18d822742373c6e713a51b2636489d08d8f1b1c4e846c38d8627422dbc5b71399200e00288128eef1ddc4ee47ff801223423eac2670fa91d663ac89da892f125c4f241d783ae274a24ec49d13c91d763ae89da8ffb001c446420d841a275210ac21513a9084e10989d48cdb082c4ea4211842227522dcc66d139d16d62dc89cc8ae716d44e644af895e2722255c4ab139103de07b89cc8adb15b44e540f981f2273207dc0fb13990a9e13182a684ef09dc4ee427584ea277207ac0f5139913ce2b989ca805700ac4e440238046272212dc25b09e51d6e3ad89da8eaf1d5c4ed47558eaa276a3fcc5d50b751a160b986858d0a27423fbc9d30fef041c3fbc1090dcd1fb6184847a8fd70a0c1fa47758eea27721b2c46506cb0d944e947e9936e1fa647589788fcf22dc3f3c8ab04911f0e13187c28fcb078c3f2c1ed0fcb274c3f2c94713c91f8e03c87e380fa09c23eec3a30c791f6e47687db936e0ab23ecc9bb05591f5e18487d385060d1a00dc01b15851f4662c8c5a8f9f316462e47cd98b2317a3e5ccab195d1f266558cb08f8f32ac65647c599a6335a3e0ccd319b11efe6698cd48deb1bd467347bd8dea33a23ddc6f519c91b963728da48db71b6c6e647b998b231823dbcc5918c51ed66558cb28f6732ac65a47b1995632da3d7ccd319b51eb66698cdc8f57334c66f47a98dea33aa3d3c6f519d91e963728da68f3f1b946d4479d8db6373a3ccc6db1ba11afe35f8df68d731ae470346a38d46383a3cacc5918c91a6637a8cee8c2b1854727401980322f8a2f1c5e31c69195634c8e3c802f005c5fe464b8caa192e32582488f1b04543c6c11d04890f463fa893a879f0f3c1e8c3d10489076e2b581da8f1710443c5c40312691e264e6878986021e2607180f88f0f02940cb47858c6e1e1608086348f07) (ReplayFast.packedGroup 6 0x17fc1d2c601074b17cc1d2c603074b27241d2c3a50acf027c2b3c4f50acf01942b3c0630acf27742b3c65d0acf274c2b3c86f0acf0db42b3c56710ff276c43fc87f11031044440c78b110324f4440c565110307e431b487f8cf61f1243ec44713b921ee2ff887b8c0621ee4e4887b813e064a43bc5fb10ef183c26c43c7819e0f1a43ac9cf10e7176c439c5d110e72734439c30f10e7219c439c9dd10e71c1c439c06510e70a0c07948678b7a12ca3e8c1090d811c66480827c8cf719ec4e640958ba202564e68095812a1c66201871990ce1c664e787198bfe1c664e48719813e21ca237c28d08df0a0c237c86b13b9025623780948c1317a4304c90904f902562e880958e3202564e68095861e02561d68095812a18263e886098c1221d64dc878a90df273c437c64f0ccd18262e886098bb6182638c86098c1221be45f89da8fa3176c3e8c5d10fa327343e8c30f0fa321443e8c2830fa327743e8c9cf0fa316f43e8c28d0fa318243e8c9db0fa3219c3e8c11f0fa30eb43e8c9b90fa306443e8c6670fa3027c3e8c1030fa300ec3e8c9c90fa3212c43540958e3202562ed809590a202562e88095939a02561878095868e02561a5809585660256224809580fe0256240809593ca02564d78095812a1f460b387d1858a1f463e8886f8b2e21be4e9886f8c0e21be02d87868c132734304c30f0c132134304c07f0c111c662e88719939a1c661878719875a1c66433871990de1c664ed871989921c6645f87198e3221d61468875850621d63aa887593ba21d63998875939221d604f887590e621d64dc878a8e33176c38cc5d10e33273438cc30f0e330eb438cc86f0e33276c38cc8bf0e33132438cc6370e33219c38cc3650e330d2c38cc2b30e3301fc38cc9cf0e33130438cc9c90e33027c38cc8730e33104438cc40f0e331e2c38cc9390e33181c38cc2e90e331c6443ac1f910eb274c43ac6e310eb193c1b648738e1a273a437c86710df176c437c85110df1744437c9cd10df0c3c437c7c510df022c437c0f910df00dc437c9cf10df180c0cd486d8e6602c2435c9db10d712f4435c7330ea9219e2e88867939a219e433886b939221ae187886b813e21ae27a886b80ca1c1a42ec93510bb24dc42ec8e910bb2424121484b914e212a304c84d0c130a24304c3470c131124304c60910b9212e45982488f8b21343e2c2890f8b01fc3e2c3470f8b0acc42540b1814602c604f84a4812b0eb404ac449012b0fd404ac09501631f14058c0b110d70e4c435c38710d71e34435c24510d72794435c78b10d70adc435c9d110d705bc0cc44b984ce12e2433c5d110cf2734433c30f10cf21ac433c28910cf276c433c28310cf2774433c86710db13d4436c06508ad21ae2ed886b8ba221ae4e6886b861e21ae079886b80ca1c1a304c3910c131824435c3f510d7274c435c1670fa1147e08782488973147c25c48678e66219e25e88678146219e04f8867894a219e27389ce81c30294070486593b621964538865926e21960fb875690c30dec430c383048921462ed88518ba221464e68851861e2146428886190c221964e48865813e219627a886580ca1c1a431cdd310c720dc6ea4861939e21864e68861861e2186331886193ba2186141886181e6218603287068cc7139c33144c7898e272242fc93510bf075449d485d8902279242bc24910af136442b44f78ff613da42dc28913b5215e47e862a898f12f4263485589ce12ca41bc849106d214e03b81c090a317f44e7484f84560d9a425c2c9046d1976187865d88aa19764f2865d89b21976425865d8bc21972426c34d109b28d41a5465d85120d1a112c22506cd0e962e883a5939a0e9618783a58cba0e923e8c6f30fa326bc16245679172159e3fd85678fa2159a425c9db109722e4425c79711c902864ed80a18ff602864ed80a18e66028645c80a1897a0282423c8fd108f229c49b4843920e24e2420c64f049120de423824290432734410c30f10430a24079481b80fe08da40bc05d046d14be29782428ecb35643b2c7651aad1f2e69d87cb9a6e1f2e3e487ca90270a24409c39107e9204647e89408f97353c3e5cd4b0f9735943e5cd610f971edc3e5c7b50f9736543e5cd930f971f2c408c7c1102337943de415182a2090a3a5c6ed0e971bec3a547d183ca24da3e7c4510f9f116c3e6c9e50f9b1bcc4e947c587f21f16240834a8f070a0c07947678512189238bc099048902863cb875481130224050c0a1046d1b963f082428db7163c36dc35f06991afe4e586bf8992157234ccd451abd19566a28d5a8bc7347469642f39a3a34ca14cc2f305310bae17582988aeb31f43c142e398fa0b8a16bc2d718d912866018c1c85eb300c61142a997b62fb214ecbdb17e509ee14e82a884f31c5c13cc27904f709ec179c2f305b71b9416dc6db05b71afc16dc2db05eb1a6417ac655052b178c14ac4a1052b0a5417a43a58ba215d2176c7f507490a5614a82ec84af1d9c4ea401b8036095a172c01b05c9097600d825c8f63006c3e6471780361ec213cc01b04f109ee00d827a85e7006c17946e580361b9236dc01b0db51afe00d86be85b7006c16d469980361a6232ac01b0ca9178e00d85e28943006c25042f580360bd2176c01b05d9096600d8258852b006c14a468f80361f12218c71712c50a5e4ae868e846b)) (q (ReplayFast.packedGroup 6 0x18ea4ddc6ed0e592276032889d89ea2276050889c934b110c49a435386a627924d0c4a105ad267e04f8190933713244cdc9db133712ec4cd468f96ae1a3a4cec0310379266e4e4899b813e26662658999897626664e48999843a008a4cbc27f132f0c2c1a349958992276a4c9c2d91319263e18782ec931b0c2c3e9498785120fd21fcc3f9130f28dc1fd49758716276a42bc85713c9086e092821a92e309841e0496f8d0a25be339819a92db274c4b6c3bd0dcd25a649e896994ee24ea04bc78d012f025c0df4965901a2596470844c92c717fc4e4496186362772392c1f50e49257e1d1895f8d021b1a4aec41f037d256e08c895982de06524abc907126d180e4e786038cd6180e33386038c06255e032802292a7138c4a9c60b0e0d25460ba89498232066a477c8ef0c7924fe4f2893f883624fe0b78352819715cc065c0cb0b692496113824a922b246c36344d5916a24520f3c7e503cf078c0f3429f89aa0a7a466c303119913b641784ed89da277248ac901122b239c4a049139a56244e5198d289223345c488c22d1a31243e4ea890d83da0842485c1e3042116165b985858b0a2dc23fbc7a90fef30843fbc7f70de922265f488898cf62f9a3fbc889190113b613f890283cf079c276c7f709db13b4485c1f90491240e4188903904e0d1a47dcd5911f728ec6ab410f894e043e087866491f3046c0c8473d9a2e1cf639e8d188e8f1cec3fe423193ba08c64e482318e8e08c20f2c5c103cb07941e148f7884206f211ecd2b047b08f469448f180ca23c641888d691df298431f42a7880e0a9a471c56b0d2501ee4e7807b915601ee383807b899e01ee07e807b80f616f2470c603139d236645588d98e0e235e2d984f491ab0d8432548d389ea234e51180fe8d2703f4349ca0d01f101ee03d8692916318fc458c635116322c41d148d182ee065a17fc2ff11a30c5c11b48cf929a233e4a1888e83df1f940f7c1ef1121079e3fb81e68b0f1e5c46542659ab209961328d568aff161c2bf48cd85ee08da418c833106320c4466c9cd11970c2c4ee48c9928e23264a188c985a6274a463c901127919ee158867b801219ea462c60b139115fe075857f8afe23161338242918709ac3c648c1823e230608d88c1913a1c1a45bc907127912fe1c884be915f251c4c040ad815a09d2455c0650e0d22961b6863c91471f944c0489f8756091244ec4e3139121661de885990b2092244dc8a9126d226639586e2912f03ac287489585062772449c3a31127241c36347258e4a279242cc9d310b31cac42cc24310b31a2c374471f80e206f21acc9e506b327441acc90106b324ec1acc93d06b30d6438fc8590e3f22a438fc8b50e3f0f0c38fc9430e3d0f1e4498242835706ac1e347758e661dd2449c3bf112723fc1e1417382e6224e0b686e0912305cc448c16d08b10f3e70c83cf879e385a447c9e5111f07a44e9488d8b0e22362bf8242911718f4445ca550c6d222634f8c70910f1b04443c0d30d8d20fe4f2883f907e221e46d85de910b345c442c21f1a31220e4e88883835e220e4a188838486220e1d18883819e1b0a440c94d130121fe45f885a819b033443f465f8c2e197a43fc0c904f9219649b886583ee21964ed886590ca21fe53a875890fb273443ec56b01f121de146886a8437086c1b3465b82ce085a32cc65b0cb3196412442a784320a9a126c24d13b521d64e6887589c621ce28a857280d30944034c069049521464ed885189c621462758851939221464ee8841807e0aba41dc9e5107707d424a467d983219f63258c1680ef276c03bc2810495007e4e8801f88ba007e0b6801f8ac6007e0cd801f881a007e207801f825e007e0e0801f837e007e00f807780ee08da098cbe9026304c45f343bf90760efa060c4f3017b030405ec0bd046d19ee099854489ab098426a446f851211ba32ec8bf0cbb216c3b145678ae6159e3b687068a0319ac280c6ff108113f647884fd916a24d226cc8a909b324dc26cc1f90c790e9626e83a5873219a211fc0a3047f027c11fc77d0ad903965b980e581ca2dc20dbcd2b036f08fc69440a189fa277204ac1b7012b028404ac9cf012b214404ac095074b17441d2c9cd074b17fc1d2c9c9074b027c22641b7939e06de30180a190e6273a04ac09501432144050c5db01431744050c9cd01430c3c050c9c3014321d4050c9cf01430e94050c11f014302840dbc411036f10340dbc40f036f13dc0dbc9db036f21340dbc4d9036f27940dbc1b70a03234c280c8770a032724280c09f0a0313d4280c0650a03199c280c1030a030eb421d41b793ca06de4e681b7861e06de1b281b78a0206de4e881b7836e159e33e85c0836f27440dbc07f036f1f3c0dbc6f3036f165c0dbc12f036f274c0dbc607036f0e6c0db44d9939a136618784d98b1e13662f684d981f2136601b819a81432144050c87501430e94050c11f01430254050c9cf0143270c050c5db01431744050c9cd01430c3c050c365014319ec050c1910143027c050c0a501432724050c5fb0143183c050c0a109b3279426cc4d90acf14042b3c9d10acf158c2b3c9d30acf06642b3c6f30acf1a142b3c62b0acf1b9c2b3c8fd108102862c780a1909a0286050887c874b02541d2c9cf074b21d41d2c9c3074b21441d2c5db074b17441d2c9cd074b0c3c1d2c8bb074b) (q (ReplayFast.packedGroup 6 0x3ae2c280eb81d6274a1b0c67d06c3298c1b049a18f52268619589a19976268617189a18f82268200ac9c9002b0b4400ac0150921117e22f8496861b0c3450e4a4b8706292e202822a93c7292c4e6422b8456278a539c8e114e717fc539c36714e708ac4e4493f82de24fe4f2893f883624fe49f8a7380fe104a3e0cc190f83194460b47bd9b2a1ef623f87bd8f821ef2537c4c914df276c537c38b14df0b544ef4a6d8a32090a488c72908ad02d60fc836c81370d2404dc48f0419025e08a8097823a025e05a80978136025a1dcc9d107730ee44884a3985ee28e618e834a8fc727743f1c7e3147129ae08d899e92230f04488c12f122305bc0df44a59222129625289c894d3023411b47bd9bca1ef2064c56d019303242ae4a639832298e60b8a618ca229860ae89d2940f274c503c909140f241c503c72b140f0ef450346c993a21b263648a6194de1b0a3a2c9a70e8b1c943a2c7e50e8b078c3a2c3c90e8b274c3a2c2a50e8b1d1421748f7817a23da40dc08b1037029440d4a5d939629762ae8a5d94ca15c252cc52112c9186630b86198c3229662af83a2948f3884523c47d0521045e08b880492cb059c31a478f860e1e3e2e6878f8b1e1e3e232851089bb14cc33c40c5939a031614680c5899203164b280c594aa031607980c5861e031641880c5861603162e680c5854a03164ee80c5928603164e980c58f1e031606284dd89ba291e32f8a4793a2291e52b8a4782ce291e3358a47948e18d226ec4c909bb190445f40c593ba031626e80c58cde0316062865694af078c10b4a5580ca1c1a4b2c9cd12cb17fc4b2c9c912cb027c4b2c5a312cb259452ac8ed14ab101c52ac8af14ab0c4c52ac9d314ab0acc43e4a51949e29464e68a5194aa29463298a51862629465288a578116295e4768a5791c2295e0cb8a57806e295e07e8a5780ca1c1a52ac9cd14ab0d1c52ac34b14ab03cc52ac2cb14ab17b452ac58f14ab019452ac0f914ab00dc52ac19b14ab23843834a53806e03e2528c65314a30c4c528c08b14a323b40c84a4f857e293e1908348949b2744526c6a90d41292e18580f2949305c4524c58f0825291e08387e6948b0ddc2de4a438c9617ba520c8eb146d28f618584f4947723b451dc40312f11a6e051869b91c21a6e34d81908cf314fc33cc679017928e617b834a946f22fc51bc7fb126928ce0518a338a2e065a518c8f9139128ae3768a2b8de628ae4e88a2b88362792514c4eb139d289e2268a278322289e4768a27905e25e2512c69b033500f64e8803d82de00f60cd803d807a06fa511c3f714470fd4511c3b1078128862b98a21834e150a50fc72d10b31c9410b484987ce16d23f5c6b7126d011e023809a8f970ecc3f547a3917e1e8e43f824a88830e4c220c44112691e863d187a18f420d1a39ec9e50e7b23fc39ec8490d1f251c1e144cb863a0d32215ce11085721643e542db90b210aa13cc73d04f3132c13c42958e7a0a5626582da84bf1cf412fc4cb0529005e00b825e8037132c00d42e589960b9212cc4cb04b10c46265868e853b1cf414e425d84ba0c423d8c4cb0f611eee42c87ba88ff216423f44859c221212154c73d05511ef670887bc8f8321643e0433390b20cca14cc4cb05331cf414c4a1d8e7a2f7a50dc73d17c1006600c8bfa943306a41084a17808618d20f3c72503cf0e8c0f3c1e713a10c4e1898a17861e25e20d3c0cf034f069c1214a1582f228560b68a158b2e28564e88a13920228462f4827c82471844091c1231391283e0fa8a0f93ca283e37d8a0f8de6283e4e88a0f8736274a160c3bd13a50ac61d182b185620b02506c9cd141b1cac2dd42f185060bc2326c64d141b190c4f44a0b80c6282e18d84f492c301944b0c4e712c3258427a480793ca201e4808806813702d404d4a0988060662502c9cb140b14545024a0793a6281e3718a0794da1b82502c4bb0ad927862f489e184862786484848691f7114412248d7881a08961c2822486bb272c1aec4bb06b9195644286548d0b010412242f1871a0fd2173c81d0543253c4be417982f20a8634289d2802f006400bc2f1002f2ffc00bc01705432f9c150ca2717d10976265825d84ba0a865c682a197160a8615082e6910b35b4442c8fb1add21666da885985b236da00cc0190e7b2f5439ec8e117ad132e4e584cb957e132e2658abc802f2fe400b42e78f620b9a082c1050dc1129644284a58e7a276a10dc85913a5054e10d8153880a27820a7c153029f053c252462b80ca235a14fc29f0c552806264856c93f312ec4fc49fd85da25024fcc5ff0c6927de379872c93eb23fc49b49f392020f424f8c7f513e320044cb49ef967a27be05e8b3e8437277410dc3890437278410dc8ef043718fc10dc9db043712ec10dc21b1391275e14089d68e2f02cc38b49d793ae27724f6c1190339168e2ff85a38b461c324f5cd1713d7089c68c49e3824a0d9a4f0c9dd13c30e244f0c8ef13c318fc4f0c9db13c3132c4f0c4bb13c30a044f0c9c913c30ff44f0c06313c308744f0c27313c3266c4f0c25113c302cc4f0c1190e2d277e4ed89df8996277e25d89df80ee277e10e89c893b318f44ecc63713b3222c4ecc8e113b1076e0ed89d293b327244ecc06313351aee35d89d98cf606fa4ebc0630141271647089c58a42066a31dc15b13a5120e39284838906) (ReplayFast.packedGroup 6 0x17340e9c1d3076f27741dbc439076f27241dbc5ff0769074e1de836081cf2794073c9b901cf23f4073c93701cf074c27440df81be039a07dc9b901f7260407dc93b01f72a0c07dc46501f7240407dc9d101f7273407dc9d301f715ac07dc39b01f705b428740ef93b603be2ed80ef80fe03be15e80ef8ba203be4e680ef937203be07780fb81f60ede18583b786260ede32983b793ba0ede47683b791d60ede04583b7823e064207dc5d101f7176c07dc07f01f7276c07dc0ef01f7273407dc0fb076f0edc340c0650d031c1c340c1230d0308d442643b78ba20ede2ed83b780fe0ede1db89da8a570ef4295c6e30a571ba4295c94d0a571a0412443b7946a03ca07dc5d101f7176c07dc07f01f7200407dc9db01f70b5407dca3501f70af407dc0fb076f26e41dbc85f076f24d41dbc8b5076f0ef41dbc3b70a57019433343b7946a03ca1daca5501e5091e1a182478f7a091e6c982478f6a091e1a08247910a357207dc9cd01f726e407dc9d301f703ec083c313020f194c083c8ed020f23ac083c08b020d03ee4e980fb93b603ee20085f681df28d4077c2d501df2004077c9cd01df26e4077c0ef01f70c4c07dc98101f7217c07dc93501f722d407dc5f701f703ec123c40113a503ee4a680fb877a03ee1b6866a81df0af4077ca3501df0b54077c80101df2734077c8ed01df239c077c8eb01df03bc07dc9d301f703ec123c653048f0ed4123c5ff048f091c4e443b5937217ba123c08b048f049c0c840fb946a03ee15e80fb91da03ee47580fb81de03ee4e980fb91ce03ee47480fb939a03ee4dc80fb876a03ee51a80fb85aa03ee40080fb8bee03ee1db80fb939203ee00180fb939a03ee2f780fb824e03ee2f980fb81f6091e032824780c6091e333824793ba091e3278247877a091e53b8247873a091e1218247920a24da07dc0fb048f00d4123c52b048f091c01645ef89b214021dbc9f9076f17fc1dbc8a90a010ed62f6884c81df2734077c0ed01df194c2fb40ed939a03b604580ee80ff276c03fc5db00ff174403fc9cd00ff2a3403fc9dd00ff01fc076c9fd01db23b4076c8e701db23ac076c28901db0d24076c5ed01db03b40c842358bda11a2118c9d1046329dc118c6d9142102460488231876a08c61188235846a0eda076c5db01db1744076c9cd01db26e4076c8e101db19ac076c11f01db2384076c28901db0d1c076c5cd01db1194076c30701db0d24076c32101db0c74076c0ed0bdf1d7c2f7c5650bdf2a542f7c3bd0bdf192c2f74a95823e2a564708a9591522a5626c8a95952a2a5e1c58a9787462a5e4e88a978836113a08fc11b023f047c54bc663139103be07789cc952b2a4c54ac9c9152b18443314a9382362a4e093863c81df05dc077c0dd01df03f4077c06501dd2a462f68a918b1e041e0bb819681db0884076c0ed020f17341a341018202041e083866a951f0a241a44a7790320a822a4c54914ef154425749fd939a27f64dc89fd862627f6144834686c316f433341e582b60d8203fc9db00ff0a2403fc07f03cb176c1a4407f951a01fe4ee807f8ba201fe03f81e48b8323fc2e0c7e1127507964dc81e5939a079618981e593ca07962de81e583ca170604f85c1939217062ff870683cb27340f2c9b903cb25e40f2ca7703cb26e40f2c98103cb250c0f2c31303cb0db40f2c8a903cb23f44fe40ef90f61c1a03fc9e500ff174403fc9cd00ff26e403fc8ed00ff23ac03fc1e500ff283c03fc71b00ff1bcc03fc59700ff21ec03fc07f01df1734077c5bd0e0d01fe2e8807f88ca01fe287807f937201fe4e6807f91d601fe476807f855601fe3c3807f81de01fa0f2c9cd03cb27940f2c8e903cb07942e0c9450b83251c2e0c9d30b8328542e0c2ab0b8316242e0c09f0b83139c4e4458991d616264768589855616260cc8589813e16264e485898c221c1a0f2c9b903cb27340f2c9e503cb23ac0f2c8e703cb23a40f2c8ed03cb17340f2c97d03cb16f40f2c81903cb16240f2c5c103cb07943a64589939a162641b858986461626052858981f216260cb858982f2162650a858988b216262c489d2951b276c546c5db151b1744546c99713992a2e19183c28aa7154c360432386462a2a38cc71913a12a2e18f8a8b906e2a2600182368c0f154c13e45e5928a090a21cc5e5139901fe4e6807f858a01fe21c807f941e01fe379807f8b2e01fe4e9807f8e3e01fe303807f8ad601fe03f850e8e3f01cc38f4a8784922a1e4a189808e43270c3904a858b2e2a1637d8a858de62a164e88a8593a62a160978a858cf22a160fe81c0908321044ed4a53939a294e2e88874806300c411b4a278ef629724d5c82712f9215e4f288579356215a3e4c9cd0f9317543e446db83221b6e20386db889a1b6e0cd86db87de1b6e51386db94a61b6a541c9a9115d29e60328a7980c629e63838a798c1e272218cc9cd063313d418cc0fd06330c642b54a77939a29de478870682132594084c63f021304241ce493f93ca24fe20d893f82e224fe0b7893f927e29de11b8a7780ce104a531c827139928761408a1d87160ff23e4c8270ae511fe3e4847f9aca11fe3db847f9b2a11fe6b0847f8f6a11fe6c9847f88fe28766ae8a1d8f6628766c88a1d85b6287624283339bce0cce19483328453101c114c2cb04530c0c114c2290ce103ae5b980eb96e2))))) (q (q (q (ReplayFast.packedGroup 6 0x41e3fd81078206041e08881078442041e4258107859a041e49a81079282041e2188107871e041e38a810786b6041e3888107863a041e2f68107920e041e1da810786e6041e1b5810793ba041e09186da82031624080c8eb020323b4080c101020f2734083c197020f027c083c9c9020f12f4083c2f1020f15244ee410193ca04060fa810182f204060fb810193a604060bb810182da04060ba81018b12040608081078a922772080c9d1020323a4080c5e9020323ac080c8ed02032734080c235020315e4080c9e502031fec080c9b90203047c080c5d7020320c4080c30b02031734080c3070203041c080c78f02031194080ca91020301ac080c6c302030d6c080c49702030d24080c41902030f04080c28d02030f5c080c3dd020324dc080c3670203229c080c735020313c4080c1010491175e2de87068b1327342c4c9b90b130c4c2c4c2a30b1327742c4c5bd0e0d0a8e2748782846b22cc11ac8e7046b1ff411ac731046b1cec11ac9dd046b03ec4e441f7939a07de4dc81f7846a07de0fb82a391ce0a8e4c082a38da619aa11ac8ed046b060c11ac979046b260411ac6d3046b23c433741f78dda07de4e881f782e207de2bc81f793ca07de0fa81f78ff607de4e681f7937207de15181f793ba07de08f81f7846a07de0fb85898ece16261c685898836162622785898596162649f85898b1e16261a5858986b6162641d8589851a16261eb858988ca16261b385899302162639a8589925216262648754846b279411ac5cd046b0c4c11ac653046b119411ac2350b1310a41ad41f78ff607da253c9c9094f12f417841f7937207de28081f78e0e07de33581f7914e07de36981f7926e07de4be81f783ee129e3b884a78ee6129e3ae84a7851217da151c9cd05470c2c151c4e905470a0c07941a1818a068603f81a18ba206862ed81a19372068615181a18342129e1db84a7939a129e4ee84a78616129e4f284a7888e129e4e684a78bda129e4ee84a78616129e27484f4834315e40d0c9b9034327340d0c1a1094f06b4253c979094f23b4253c8eb094f1524253c4a70b1329ac4e44549939a15264f2854986161526274854989ea15262f6844689d3019438344a793ba129e273865685470a8c253c9b9094f2604253c9b9094f06844bc42a38ba20a8e47682a2876b0d7c4c642a38b462732085c3a30c6d03ee4e680fb861610e2073c6b3126d03162e880c5939a031606280e793a6039e07380fb91da03ee47480fb91ce03ee47580fb81f6042e08582a385460ed61da84a78b2e21ea1dac2d310f50a8e4e682a393720a8e4a182a38b9a0a8e4be82a390320a8e4ee82a388720a8e2ff89c882171744085c9cd0217285443d40fb818a03ee4e980fb8ba203ee4e680fb81ce03ee47580fb91d203ee47680fb80fe03ee3fd80fb8bb603ee4dc80fb8af203ee08580fb801203ee4a180fb92fa03ee1da80fb942a03ee0cb80fb814603ee05280fb813e03ee4e480fb897a03ee2b880fb8bd203ee4e880fb81f60a8e2b182a3894e0a8e08e82a38f1a0a8e33282a381a20a8e54282a3825e0a8e10282a38cf20a8e0dd82a3884e0a8a1dac9b9076b17441dac9cd076b250c1dac5cd076b1c1c1dac5d1076b27341dac819076b27741dac5db076b01941dac4e90bd5042e4dc810b876a042e4a2810b821615264ee83b7903225f2085c3b5021701fc085c0c50217274c085c5d10217039c085c5db0217042c1dbc9cd076f0c2c1dbc065076f17ac1dbc9cd076f0c2c1db44e986160ede14182b282171744085c5db02172734085c30b02171004085c43902170014085c7fb021726e4085c3b70217165c085c179021705b4085c71902172744085c54902172404085c58d0217042c274c84b09d30adc274c35f13190ede2e883b78b1227321dac0c5076b274c1dac5d1076b27341dac0e7076b23a41dac5db076b28541dac58901f723ac07dc9cd01f723b407dc8e901f7285407dc19701f7027c07dc9c901f7019407d42f1813e0bc64e482f189ce21b20e9c3ab05e103ee4e680fb89ce03ee4ee80fb861603ee14180f281df2744077c90101df1f4438c40e79372039e4c080e79286039e2ed80e78ba2039e4e680e78626039e06280e793a6039e03f80e781ce03be4ee80ef81f603be07781d39096074e081836081f726e407dc5d101f7273407dc31301f716f438340e781ce03ee4e680fb937203ee18980fb85060ed2073c9b901cf2604073c94301cf2734073c31301cf1fec073c0e701f710e44e440ef928603be3fd80ef937203be4a080ef91fa03be48080ef931603be1b580ef93a203be16280ef82ce295a073c5fb01cf183c073c0e7150d03164dc80c5928e0316062898081cf212c40840c580fe03162ed80c58ba203162e480c58bae03164dc80c5939a03164a380c58b9a031637980c5858a031647380c591da03163fd80c5917e031626480c58b46031632080c58cd603161de80c5908e03160ff80c5818a039e3b3875680ff176c03fc5d100ff276c03fc07f01cf2004073c2d501cf28d4073c2bd01cf0b24073c0ef01cf2794073c0fb01cf0edc073c0e703a50ede4e683b793a60ede2b583b791da0ede47483b791d60ede07683b78ca60ede11b83b781ee0ede00283b780ca0ede50a83b790f61c1a0e9c9cd03a726e40e9ca8303a7251c0e9c8e703a7) (ReplayFast.packedGroup 6 0x4a60b3812982520636097818d87c206363e7818d83ba06363798352817b104405ec935017b24ec05ec38f017b22fc05ec9db017b272c05ec4bb017b272405ec187017b06f405ec9d1017b063405ec40f017b063c05ec301017b02f44b0c4f312c3145c4b0c5c912c3114c4ee430188ae0c06032830193320c064ee830189d60c062de8301860227324a9c67912a71ac44e848fb906223ee187897891c70194471ca7911c70ef433348e1872623861ce88e192e20ff246cc8bf11b323644ed48df824e237e2fe819a91b30dd439448d7939e235e1bb843e90f7082443dca0f05890c564e583158fea0c52091c12313b5219e433887b937221ee4e7887b875e21ee4e5887b80fe0d5a433c867139521b636f866690cf273c433c3af10cf01fc433c16710cf26e4433c72d10cf1c9410b4865939e21962ff84ca90ab13ac2b9483d8ba21cb241dc3c110770d4c41dc071092d20e60b688398bba20ce3c3872e90230b54408c9db102313244e54801944620061e08801947e0fea3e8c9cb0fa317a427945378a6e1f4629a84d08967273c259c4eb09651f364df83568f4720cc3d1c3770f470c3c2b940b983be02e605c850e810b0774042c08503bd1dc66a18771922635023a2c77113a517ae2f485eb8e8a274217fc9d305ff06d417fc94d12d9047e4e6811f8bd6047e17f811f862e047e045811e8f1f1c6c3c1c72504211d464e98751929e1d423b9c8df0c991dc64a387718de611623aec6530bd51d6e0538a6888a7273c229ca450e0d0f0e22983c388ba1f32100c20107851cfe1bb89ce8e77245c361473593a61cd61de87358e561cd6374873594e21b82331c4e30cc51cc60b3866c8e4326644ed471593961c563f087158a7613ca36dc4950db7125c36dc42711f51aee41888d881c3022c070468d946a1a3200cc01918211a4e00c8c0e84bb097450d46119072184641e89e8824f1844093c12713911a0643389ce8cf30e3c35d401f88b6007a331c9611399140628089ce874b0e944e740ed81da27921dac3b5139919061c987a28987130c4ea45d78e4227522e4ca0b1399170e26489de8b130ebc46b42cf8992272a153c2cf054d15ee4a989ce8a9317f443d44f190aa273a265c663139d0f2639283c8894f0ec4525444191da1102224c693139910c639f87fc8817108411b43dd91760f764808940813b027412241fb85a207ee00884908203351c080cd49020304046a140ed83f603b21ebc4a507af170c4ee43b58ba20ed628b8572872b23b41cac46b072b11944c04373939a0dce2e9857286d727541b5c5db06d727541b5c6ed0e4d0d9e45f8934859b0e3c166c465059b262c166433593aa0cd62ed8356862b176c2b642cd93ca0b360fa835a85472754151c6fb0e4d08d616a89da84632774118c315081507de0b383568343319c0d0c17918d1047e47189cc81f720644bc40ed88360d8a062c38f018b10f449d407f818a01fe4f2807f80fe03b62ed80ed8ba203b607680fb81f6047a0b4c11d02d304540b4c3c102d30dfc0b4c3ab0891047e2bc811f939a047e4dc811f858a047e0b3811f883a047e2bd811f83d2047e4e9811f823e05a64ee816986160a8a08fc9d1023f273408fc235023f047c0b4c169034311a40d0c979034326040d0c66b034320a40d0c3bd0343241c1184169813e129a080cd410203244c2f140fb8bb603ee06280fb93ca03ee03f80fb8ba203ee4e680fb937203ee07d8101850604064ee8101820205a647081698bfe05a62fe81698b4605a64e4816991da05a62218169813e05a6189816989961b6a080c5d1020301fc080c9cd020326e4080ca37020323b42d140fb939a03ee4dc80fb93ca03ee07d81018626040647685a281f726e407dc0fb02032734080c34b020317b4080ca37020323b438640fb8bfa2942076c1a101db0314076c9e501db01fc076c5db01db1744076c9cd01db1724076c10101db03ec076c8ed01db23a4076c8eb01db07dc076c92901db05a4076c2cd01db03b419ac9d3066b1bb419ac9d1066b05c419ac8e103310b3652782cd8ca60b361a382cd86960b3618e835e82d31fec0b4c5d102d327340b4c28d02d30a0c0b4c28902d327740b4c87702d305a4166c9c9059b049c0c841f78bb607de06281f793ca07de2e881f78b9207de03f81f7834207de08081f781f607de47381f783ea07de4dc81f7939a07de0fb82cd85060b364ee82cd86ce0b3616683358b7a0cd61b58666859b1734166c33505990dae141836b93ba0dae144836b8ff60dae081836b80760dae425836b84920dae264886482d3028c0b4c09f02d327240b4c4bd02d3296c0b443678ff60d9e4dc8367871e0d9e45f893682d31ccc0b4c57102d30e540b4c75b02d303440b4436193a20d862f486c2859b11941ad41f7937207de4f281f783ea07de3fd81f7939a07de45f81f7926e07de1c781f783ee0b361a582cd86b60b3623285cc83ef27940fbc9cd03ef17b40fbc10103ef03ec0fbc8ed03ef23ac0fbc8e10321048e3ac812394ea1d5a07dc9b901f703ec4c04107806e267207dc9b901f7273407dc31301f7041c07dc6d301f703ec091c9c90247296c33341079372041e4e681078626041e4e981078802041e083812381f6048e4e4812394b6199a07dc0fb02470d844ee410788ca041e4dc81078626041e4f2810783ea)) (q (ReplayFast.packedGroup 6 0x10ae6a8842b9aca10ae3db842b800210ae3de842b8856184e6c986138ee2184a4f5c12f10a527861b387f0906720cc0cb49df8ab61c8a429c853037d26be698899d9a8e091e3fb824693330ee41b149718baa25c64e3872c8cfb19f44e746c593a21b164f286c58d1e1b1638286c58d8a0efa123cd63048d1a4e4e9869382ee1a4a3a7c9cf0e9f14043a7c94d06d91a4e4e9869381ba143a329c9cd0ca713ac2db45f9864217e632985f686430c842fc411f80ca047e273811f823e2772346c53d0d1b27bc4e844a58d1a273a14dc29b13a10f5e1de83d78e9e193200bc019002f30c400b401984ba006600c83d797ea0f5e1eb84a593a2129634984a582622ffa1ebc25d07af00641ebc61d17e909061eb824193b609062528241848227724b0c58f109906e626e81b884bb2ed412e4241848225864f589c892a700ac4a9c035046d1f5635684f28c2318443ea491f948e185244ac82f112b22544814913929a25f2485c28d12170a0c485c9dd121713ac2e2458b8b16274a46ccd3b11b3353c46ccd5111b3350446cc9131a6922de2f48a5c911f038c447c58f111f08dc447c41906b521564a78855928a223a1c0c8bd070317f41c0474b81461d2a397c0a50e5d0ea61d48855875e0912415c9cd105720bc42a48178e0e205e08186668fef363c3fbc28d1b19146e28d88168f6b19b43dac2170f6b1c9439647a1843a09d23cbc9370f2f11cc3cbc6b10f2f049c31e40b58c6a02d605a8636833b06743cbc07303351de64768779880625e23a5c51703211cfe08c82448e1f1fb44ee468f93ca1a3e382868e8dd323a450640ad815a09b2346c1d10d1b296c28041d18cce074638381d183a20ef2093c127139d03a64e680e98ae603a607484de8cb31e5c32cc7a10cb30c244ee46139a62184e3da86139a9a3582303c6f30e5912d648589d4882326fc4bc43e193a60f8665c83e18f821fda174c1ed05d327844e8427793aa09de12b8277842609de4e8827783d209de30389e4830f0a04050407380e6061e0c38277831e09de4e7827791be09de4e68277861e09de45584f480e70ba4039c3e100e5087e10f827687c327741f0c9cb017b1fd405ec2d9017b1fec05ec9db017b0c241f04073939e01ce03980bd880602f60c380bd831e02f620880bd91be02f630980bd8d4202f625a80bd817a2792309c517139502f61d380bd817a1c1a25ac9d5096b130c25ac90d0969181e4d689f288a3078c228c1e908a31de44e843b58fea24d2180c4eb139d0ba629082e9939e0ba627587068583247c30341c1812a272a0ddc9d1037707040ddca2d0375080e228835280e726e403940e990561caa016ca2913b90096016802593f6009205ec37711b101ce2018073830e01ce0c78073882201ce03980bd926a02f607480bd939e02f646f80bd86ea02f632e80bd90f602f605e82038ba2272a074c41101d3100c074c07301d324d4074c8b501d3217c074c0e904072744101c1870407063c101c9cf0407080c160c39b05830b041da4203831e080e0c38203939e080e46f8203939a080e201820380e6080e05e820388ae080e03282038406272a039c9cb00e71fec039c2d900e71fd4039c9db00e70a24039c34700e701cc174c379139d03a620180e9882203a607482e993b60ba61b382e98ff6272a074c0e905d30ba4180c9cd060317444e542e986020ba623582e9830e0ba620782e9831e0ba620682e985d2184e37d86138dda184e507861393ca184e4e986138a1e184e2b586139076184e0ad8613939e184e46f866a85d303a4174c2e90c2717444e545f5915222da174c0e905d31044174c40305d3063c174c40f05d30c04174c2e913950ed64e783b591be19aa174c5db05d30a24174c30f05d3263c174c0f905d317c4174c2b305d30ba41dac85f076b13f41dac9d3076b19cc1dac6590dd10c06074830188060c060c38301881e0c060c78301881a0c06208830186020ed61da85f5939a17d64e585f58bb617d610185f580ca17d614485f5861e17d64c785f581f217d62f885f5856617d630985f585d217d649a85f5831a17d633985f58dda17d637485f588b217d64f285f5844217d627e85f5873a17d647085f584c217d62fa8488876b17444e5430181d20c0618083b58ba2272a180c9cd060303a4180c9cb06030c041dac5db076b0c3c1d04337877a273a180c0e906031044180c9cb06031744180c5db06032734180c30f060322ec34640e98e5a03a61ab80e98e4a03a637d80e988d603a637680e9830e03a628780e993a603a620180e9882203a6074830193960c061e883018a220c0619b830081d3272c074c9e501d303a41dac84d076b1cfc03940e9881e03a619080e98b1e03a62b580e981d20ed64e683b58a2e0ed62dd83b590620c02039c83100e70c3c1da4031810200c6039803087c309fc1a3430188060c0617683018a4202f20fec93b03fb0e3c060418d920206364d7893a825307f4094c1f502532744094c70f13c903064e880c1837a030205ec187017b103405ec411017b24ec05ec38f017b1cb405ec0bd02531bec094c6ed02531d2c094c9d302530774094c3530253056c33540bd89fa02f620880bd927602f620680bd830e02f639680bd92a602f649a80bd917602f61ab80bd871e02f622080bd93a202f60df80bd939e02f605e81298c7e) (ReplayFast.packedGroup 6 0x2a962ed8a9c92bb27444aec12f12bb257412242a7814a0a9a551c07f153926be146824a879f14fc12143998732273a0dbc5e9036f03bc12440879a76021e6a780878002021e1e780878522021e69b8087810e06de6a581b7848a06de6b381b7836e26ba516c26309af2cf426bcb3f09af28b426bc53304850e661cc84d6894b23b4252c4a515471404551c9c91547049c4cf4aa1928a2a864be8aa1833e07aa10ac9d1042b23a410ac5e9042b23ac10ac8ed042b0aac10aca1504292a7e086836089af135c3344a9d8df61cb254dc5db0421230e33588c393a6230e0b688c383c6230e54888c39186077254cc09f1533046c3064a978a3a128212cc25916ad2a5621c89dc95231404548c9d31523078c548c16d150b273c542c66b150b14045424a6994d227ba442c115110b05d40cd47b9915e274a000c7b900030004442c8851ac90aee3fd82ba951b019413649eb84420922057c9d1015f0774057c1db015f02bc4f54a858c96077253ccc210a1929de0938a5b8cc61c1a266c9d5099b176c2664435886a2752450c55b114308dc450c3c303b514e64e785398cce14e652d866a8a5f14e4297460f939e183e450860f915a183e307850094eb176c53ac5970e5906e62f481b8842b085453ac19714eb1c94538c1790e3127d63f089f48cf305b433c462b906218aa534c7ad051d29464a1897c8553006c15447f1917e1fc63f88940949f27dc4bc4a4b928e261251fc947147f0a9451fc36f147f23c451fca3f0321124e249830c8e8f22cc3a34a47823a291e3c68a47825e291e21381be947f049c38348c382ba230a51ac9d3146b251c51ac8e712d90a8640a82a093ef20c44fbc4e909e9238e0ad82448a4713d4291c87d0a47238c4e943e1904626121e9c3d307c3148c4ee42a984f60aa617582a985520f861f082e28fef1fdc4e7451d84f60aa206ec51d01bb272406ec0dd13ef27744fbc06313ef145c4fbc0a313ed286e4ee8a1b80c6286e18584fe93f7176c33649f7861613d22ebc5d713a9279e1d1836093af176c3db41078102041e083823684cb09944ea49a193ae27721d7c5db0f6d09962ed84cc810f35bc043c9dd010f021c132c265075f0f3c1d746138c26275248fc8110b851fde1de866a8f6f26cc4fb404b83b2012e025850e850b0a143dbca1b0f6f34dc3f4442b93a610ae2b587b6875f10ac14842d1846e0b462c782d1857a0d3a008c3af00232794008c3a90023109c1a9400d93920036248800d85a2003600680118022279a3f4c2f30fd335343f4c1010f9b359c3e6460993a2182630482428f9b000412347b783b61ede02581d881bb03743dbc30f13411ece3d98a108d4f247c34e469f8f560a1e14389fa8c27176c3e640df96e6037e06f8b708bcb27542f2c9b90bcb01fc1ab452390461042286c69f14450ba63d582e98f520ba614382e9850a0ba64fd87f6848326a4120c9471301037628b80dd8a46037628680dd814603763db80dd81ba090647582418c2609062f2824193ca090651a82418d4e090617482418352090612089d28bcb268c2f2461391d6184e290861382ce184e2bc86138d76184e455861393b6184e30987e992f21fa63f48a3f81fa28fe27a8a3f851228fe4f28a3f937228fe1838a3f864228fe2b58a3f93a628fe1208a3f85d2084251ac8eb146b26e451ac3131341184e4d1861381f6184a06ec7b701bb145c06ec52301bb143406ec0a301bb148406ec8ab01bb03f406ec4f501bb23ac06ec30701bb1aec06ec97901bb25ec06eca3501bb119406ec9e501bb26e406ec0dd147f274c51fc241147f084417440dd93ca03760f480dc946b20c451ac313146b2a044bd47b791d61ede4ea87b793721ede18987b78a2e1ede05187b78f6e13d20f2cc1903cb079460b4a2d967a28b629f8b3e94530a1450d449d945e12724d0c5171343028c4d0c7b709e917962e085e58bca26023fbca1b085507ee3de81fb981607ee50781fb8d7207ee4fe81fb991207ee3ce81fb85ca07ee24981fb861a07ee5f881fb980e07ee61381fb8d4607ee50581fb990a07ee3ca81fb865e07ee14781fb93de07ee61081fb8d3e07ee51181fb990207ee37a81fb865a07ee14381fb93f607ee69d81fb9a9e07ee00b81fb866207ee00581fb8f8e07ee4e481fb803607ee13d81fb855207ee3df81fb850a07ee50d81fb9a6e07ee6a581fb9ace07ee00081fb848e07ee6a381fb9a6207ee17981fb847207ee0fd829881cb03945b843e189420b5a012c025139109064a78241903225ea0d0c1a107c104061208100861b2ed4186447f8fee11fa3dfc1a1134109e60d08279976a09e61208278852b068414acbb50529097e5da825e84f72ed413d45e38482178a3ddc7f70f750bce12082f28533068414ccbb50531002e120800a85af068416b4017802e1efe0d087be8937068424dc0170935288e0d08c70943709046904a118fee364200cc0191851097612e8bf6941f00646154a0b834231ca4fec1a118e927ee1208d2293df0904692499d8fee364a447c7f71b291ef612e8bf48b17352c2c5cd310b17359c4ce40e596e60396072858a8027004c012452d939214b601a852c8baf01fc2eb47b780ca08ba11dc23b049903764f280dd81ba223a309c5c1048501060208613808a0772307c60f0c2717ec124442b8fee10ae69d842b9a6e))) (q (q (ReplayFast.packedGroup 6 0xe664e4839989760e660518399862e0e6629d83998a620e662178978808301041ccc9cf0733208c1ccc9dd0733209c1ccc831073310e41ccc96313ed0106061804193a601060208399896a27421acc3a31149031e35b86368083274c020c0c30083031c020c9cb008301041acc16d06b30d641ccc4c313c90d664ea835993e60d6615a809383d2024e094841e80832754020c9d300830aac020c1970083066c020c9f3008315a4020c09300832794020c1e90083260c020c465008301041a943399152255a161c7b30587195419c42a7916a0a9e473893481df12ec077c39901df197c31f40cd93a203364e580cd83d2033609480cd93ca03361ac80cd895a033648080cd9136033626a80cd91d203361cf80cd836e033636080cd83d6033631380cd877e03360668316818f030c063c9d3018f031c077c4b513a1031e4e580c7818e03be4e780ef93a603be07782a790620a9e41382a7902a0a9e41182a7903e0a9e20082a793ba0a9e2f482a78d7e0a9e2ae82a793b60a9e25d82a787160a9e15382c393920b0e2e182c38a8e0b0e161856a81df272c077c0c701df273c077c0c301df2754077c9d301df0ad4077c1e301df07a4077c12901df2794077c41f01df2404077c4d501df260c077c7f101df2504077c8c901df233c077c9db01df0e4c077c8a901df0e74077c19701df237c077c3a301df06dc077c0ef084b110c212c63f084b109425cc54b0973272425cc7c309730a2425cc043124902e64e980b9884202e2200c82308032774200c81f08032054200c827080320c4200c9cb08032a6c200c8f10803100425cc0f9097310e425cc0e30973071c25cc9c90973065c25cc8df097312ec25cc4070973179c25cc4b9046d05564768155832e05560b6815582f205564ea81558ba605562ec81558b96055654d81558f1e05562618155838e055613e81558b1a055607e8155889205561cf815580ca05564ee815582aa186647986198c321dda20fc9e5083f274420fc901083f23a420fc2ab083f0e7c53840c793961fd205cc41f017315ac05cc0b9018f1a140ef40c38186031e3fa89ca8187030c063c0c70def176c4e543d191da0f4647383d192520f4638683d18c7a0f461d183d18cd60f464fb83d1844225f2063c9cf018f1f6c063c6a3018f1eec063c8ed018f239c063c929018f1c34063c63d018f0e8c063c707018f19ac063c221018f23c44be40c38d46030e4e780c38186031e55189ca8187273c061c3d101871a8c061c9d301872794061c88f018723b4061c8e90187239c061ca0f01870d5c061c7bb01871cb4061c1e901871bdc061c6f901870aac061c70d01871e5c061c17901871364061c66b018727dc061c707018725f4061c3930187245c061c8bf0187030c063c221018f1d7c063c64b018f031c3c8c4650f23276c3c8c3a30f2307643c8c6c30f2302ec3c8c9e90f23272c3c8c5e90f2320d43c8c5e10f2321e43c8c5c30f231e444ee4a0f8bb6272a505c1e9042d223e3ed888f8bb6272a3edc9cf0fb70fbc3edc9dd0fb71eec3edc9790fb70ab43edc6bb0fb720c444747bb847e272a35ac3930d6b22fc35ac3fd0d6b0a244ed43d18d460f461e886b5939e1ad64dd86b580fe272a1e8c6a307a3274c1e8c9cb07a305b41e8c5db07a31fd41e8c23f07a31cb41e8c6b507a30aac1e846a38d461eee05187bb813e1eee4e587bb93921eee25d83148d471eec351c6a30fb71f6c4e544c18982276a3edc9cf0fb7176c3edc3af0fb7184c3edc72d0fb71c943edca2b0fb700f43edc7db141723b4505c70d141719ac505c6bb14171b4c4be47db939e1f6e1f787db93021f6e4ee87db88ca1f6e36987db86a61f6e33587db87061f6e1d887db880a29ca351c9d10d47274c351c16d0d47065c351c8ed0d47273c35147bb8f761f6e3ed8a0b91ce282e4768a0b8322282e0938a0b939627f63fa85ee8fb71f6c4e5499d8d76223e21c89628fb71fd43edc9350fb7217c3edc9810fb722d43a747bb93a21eee4e987bb82da1eee15587bb939e1a8e0b686a3832e1a8e46f86a38fb6293a242c7bb09090ce619c8a1085c3283c170401980321a8a3deca0f0d45097612e8c0c8d730974605429d8f7a302a13dc27b05390d0e1a1888e86830d044ce42e185c227f2351c6b913f90b7e16f8a0a861b1a8c50542ef85de0c322f7c5ef139d27de41389f691ef23dc4e54a478e5a084233cc1e30cf11b6e36d89e48c0714e4301475d8eba2732403c04d100d271e4e38aa4934f269c5524a3d948e27420e8c1d1139d20ee41d89e48c0f26c43034a23944627524f7c9ef139526ce4d98aa4942f1fd44e542ff947a273208fc4e3023d06ce0d982fe8a5b00fc50b44d59346135218bca6713950a9e18b82a6804f009c29647318e6227522c4c1250b11162e4ed858b9a86162e11e858a945b3204516cc0714f120664a288199032260a511c5d10e4d0f763fa83dc93df1fd42b6468d945a1a3246ccd4f11b323646a142dd85ba288a47bca6711ef1abc31f480780a2201e2ad88078df6201e2cb880791ee2742100c9e504032404100c201100d0e7e4f2839f8a620e7e2f4839f877e0e7a44dc8fd1135064e0bc8192851f0a3c4f741b7928a06de4a181b68f9b34dc3e6cd310f9b34e43e6cd510f9b352c3e6cd470f992a9e21c89c894cf15c4533ca670a0d) (ReplayFast.packedGroup 6 0x272405cc0b905472744151c2b50547273c151c8a3054717fc151c8e7054727f44e540b98172056e151815b82b62742151c0c305470104151c9790547239c151c9cb05471fd4151c33909490a8635389e4817320c405cc8270173208c05cc9dd017310e405cc9c90173205405cc0410173273c05cc5ff017313a405cc5390173193c05cc0b91395056e4ea815b92fa056e3f282b48187030c0adc6a302b5071625d81c5899207164e481c59342276a0aec05502bb05c4419415b9396056e061815b93a2056e020815b8542056e4ea815b856a056e487815b8fca056e4f2815b92fa056e51f815b903e056e051815b813e056e2f5815c81870104061c0c302b71bb40adc72d02b7176c4e540c38186056e4e5815b8082056e4e7815b8542056e0ad81c5933e07162d181c59392071645581c58cd6071632780b882b701040adc2a102b71de40adc81f02b717a40adc15b038b028c0e2c09f02bb1df418b415b8ef2056e476815b87de056e4ee815b855a056e418815b933a273a061c9cb0187049c061c0410187273c061c2a1018722ac061c66b0187193c061c0b901872724061c09f01871c1c061c0c302b727540adc19702b705e40adc2b502b723c40adc72502b706940adc97902b7239c0adc3a31229030e04f80c38d761de205cc9cf01731d0c05cc4bb017327e405cc63f01730e8c05cc1c5017325e405cc8310173207c05cc5e9017313d405cc0a3062d01064e5804193a601061cf8041854601064e88041808202e606180b98172056e09d815b8146056e18a815b9532056e25d89c882771fd409dc9d3027705b409dc5dd0277183409dc2ab0277049c09dc26502770e5409dc935027722b446140b9873e02e606180b993a602e615180b993a202e654c80b9939202e602080b9877e02e605280b9817204ee4e8813b8276099205cc5db0173274c05cc9d101732a6405cc9c9017305b405cc277017302e40adc56302b710140adc9d302b70e540adc53902b707740adc15b02b90efe4e883bf93a60efe0b683bf910a0efe2ee83bf91da0efe20283bf84ca0efe1ca83bf91460efe0ee83bf8a7205760ae895c873f0a8c1cfc9d1073f12d44e940b993a202e64e980b982da02e608e80b88547272c151c2a3073f274c1cfc0c3073f01041cfc9c7073f09941cfc9e5073f059c50542a38cda0a8e06182a382ce27520a5c1c70891030e0a580c39396030e04f80c39392030e25d80c38146030e18a80c393a6030e06182a3896a27420a5c9d30297030c0a5c9d1029705b40a5c197029723b40a5c19b0297049c0a5c14b008109de0f189de81870104061c0c304ef028c13bc09f04ef272413bc9cb04ef12ec13bc31704ef09dc151c8bb05471fd4151c7eb111509de0618277813e09de4e48277939609de0518277897609de18a8277818609de4e78277939609de0518277813e09de4e48277897609de18b82778a7609de2988277885e09de020827793f209de2ff8277916209de13b82a3930624a213bc9d504ef233c15a40c39396030e0618277808209de45d82778fea09de49a8277926e09de4e7827791da09de38682778c7a09de358827784ee0a8e2ed872c84ef030c13bc9d304ef010413bc8bb04ef1fd413bc4b104ef130c4f240c39396030e061827784ee0a8e4e783d084ef010413bc9cf04ef052c13bc54f04ef1f6413bc5ff04ef20c413bc82304ef2a544e4414b8fb2293a061c9d50187274c061c4b501870ad4061c0410187274c061c1e9018704a4061c9e50187107c1ee4041818601064e580418082052e4fd814b8fea08fa09dca5713a501064e58041808204ee0b38422817304ec05c40c39396030e19a80c38186052e0a5827793a609de52b89d0829701040a5c9d30297030c0a5c9d10297052c30640b993a202e605c81be819b28bc0eb40c3819a030e061827793a609de4e582778fea09de13b82a385460e7e40a839f903e0e7e4e7839f873e0efe4f283bf8bca0efe0f48216873f06341cfca1505550e664f2839987820e6624e84128547184c151c2770547085c151ca570547024c208427793aa09de12b8277842609de0498276819b0104066c167019b0cd44e540c39396030e3fa80c38082030e06180cd93aa03362ed80cd83ee03364e980cd819a0a8e44282a3871a0a8e151839991f20e660c88399823a0e66400839987820e664ee839987ee0e661e9839985120e664e48399925221da151c8ed05471014151c3c107a503364ea80cd8bb6033615189e481870104061c167018727ec3da404193a6010606180418082033625a89d080830104066c0c3019b0334077c9cb01df027c077c9c901df12ec077c0a301df0c5c077c8e901df274c077c9cf01df17fc077c9f901df23dc077c91701df130c1cf40cd818603364e980cd808203364e580cd81de03363fa80cd813e03364e480cd8976033605180cd93de03364ea80cd862e033629d80cd8a62033621780cd927603364f980cd9306033635e80cd93ca033623280cd819a0e662f6851081df0104077c9cb01df027c077c9c901df12ec077c0a301df0c5c077c53501df030c077c9d501df274c077c39901df1fd4077c7bb01df1764077ca9b01df130c077c9cf01df17fc077c9f901df18fc077c1c501df248c077c61b01df0e8c077c0ef077f233c41f439980820e664e58399813e)) (q (ReplayFast.packedGroup 6 0x4fe4e5813f939e04fe4fc813f939204fe04f813f8ba604fe2e4813f93ba04fe09f817f8c0205fe383817f861e16f20a5c5ef029706cc0a5c1790a9104fe4e7813f939604fe2ed813f93ca04fe01e813f93a204fe008813f93f204fe4e4813f813e04fe00f813f832204fe2d1813f952604fe30d87f6804317fc010c6630cdd007e4e7801f8042007e4e5801f8082007e201801f91da007e3fa801f8f16007e42f801f827e007e4f9801f93a2007e25a801f93a6007e0a5801f803e05fe1d9817f93ba05fe2de815a803f052c00fc9cb003f1fd400fc041003f100c00fc8ed003f217c00fc78b003f04fc00fc9f3003f274400fc021003f12d400fc9d3003f007c0bfc9db02ff05fc0c6c23f031b0634127c4f5049f01940ad418d939e06363a1818d82b606364e4818d89d626820bfc04102ff272c0bfc40302ff23b40bfc13f02ff27cc0bfc9d102ff00840bfc4b502ff274c0bfc8691495052e1878040827f008409fc9e5027f04fc0a5c80913a504fe020813f88ea04fe4e5813f808204fe201813f91da04fe00f813f8fea04fe42f813f8f1604fe45a813f829604fe09f89da82970c3c020413f939e04fe1de813f80ea04fe4d0813f8a72272203ac74f07c100f648689d480430104010c9cb00431fd4010c03d00430634010c9d1004304fc010c0110043176c010c23f0043100c010c8ed0043007c010c9db00431e2c010c8b5004315a4010c93b0043103c010c40d0043273c010c9d70043274c010c277004305b4010c14b004319e4010c19b0043237c010c1bd004318fc010c4bb00432724010c0430043008403ac37500eb1c1c036c5bd0389008627a802190fa0086010806d80da01d603a824e8297108c4e5403d93ca00f64e5803d91da00f6020803d880600f62b4803d881e00f601e814b93a6052e22a814b829605fe0f4817f8d2605fe2c7835a8297108c4e5403d808200f64e5803d93ca00f63fa803d8bb600f611f803d8f1600f645d803d91da00f6201803d8ad200f6206803d884600f64dd803d93a200f60f6803d807a052e1e0814b86a6052e23386b4827f0c3c020413b93a204ee4af8248815f065c057c179015f1c94057c47b015f0d94057c1c9015f1164057c8ab11a500460088730812f0c6c04bc3b308f5004600880979396025e04b80af815e04ee09d813f9366279209dc9d3027707a432d411594ee064205cc14b032d02be21189ca812f272c04bc011012f0dac04bc167012f27ec04bc9bb0e61007e45f83b480231cc4008c9d10023272c008c0410023176c008c011003f025c00fc9d3003f117400fc45b003f007c057c115015f0474057c277015f2744057c12f015f05b4057c95d015f06fc057c853015f15a4057c8ed1071007e4e8801f84ee007a04bc9cb012f025c057c5db015f156c057c2a3015f07dc3da40979396025e2ed8097812e02be05780b983ee02e608e80b9822a02e600880b993a202e602080b9817204ee379813b8f9e04ee4f2813b86fe04ee1e0813b867a1b6a05cc9cb0173176c52340af808202be4e580af802202be04b80af939e02be08d80af939202be09380af8bb602be13280af875e02be27880af8e5a02be4f280af93ba02be39280af8f9e02be27480af947a02be46080af82fe0bfa04bc9cb012f176c04bc7f5012f025c057c7bb0321025e008809788d60102008c9d10023004404bc9d3012f05b404bc0af012f1e1c04b40af808202be207809793a2025e008809793a6025e0b68097827e025e05780979396025e2ed809783ee025e04b80b98ab602e60f182a2802304fc008c9cf0023046c008c9c900230454008c1270023272c008c9d100230104008c13b0023004405cc55b01730a8c05cc0b905e70ecc179c9dd05e7139c179c7e505e502e63f280b88023273c008c11b00232724008c1150023049c008c04100230c3c008c7ed002311ec008c9dd0023004419ac4e7066b251c179413b939604ee2ed813b827e04ee08e813b808204ee476813b880604ee2b4813a827f272c09fc5db027f274409fc7f5027f04fc19ac9d3066b1eec306413f939604fe2ed813f8fea04fe09f83358f76064209fc9cb027f176c09fc041027f23b409fc403027f103409fc56902770d5c09dc7b702771cb409dc9e502771c944cc40af939602be2ed80af93a202be3fa80af808202be18780af827e02be08e80af866a02be4e980af82da02be13b80af827602be23d80af8f0e02ba09dc9d10277010409dc4030277062409d4335939e0cd608d833593920cd608a8335824e0cd6303833586ae0cd639683358cd60cd639283358c9e0cd630783358f160cd6008847a827f272c09fc5db027f1fd409fc13f066b1eec0c8413f939604fe020813f8fea04fe45d878a812f047404bc0af012f077404bc1db012f025c09fc853027f04fc1fd418d91da0636201818c82b7056c4e742f389120bce1d982f391ce0bce1f089dc8173173423d40418172010602082f385e60cd64e583358bb60cd639683358e4a0cd60b3821685e70cd44e5410185e604021cfc11512b10a8e2ed872682b71c1c0adc66702b707341de40c387ae030e3a483bc8173010405cc9d50173059c33640419396010605c80418bb6010602080c393761a8a05cc9d50173030c05cc0410173056c05cc8310173209c05cc8230173277405cc4390173) (q (ReplayFast.packedGroup 6 0x3e4ea800f8986003e65c800f856a003e0f6800f9922003e63c800f8aaa003e618800f939e003e4e9800f8f82003e00c800f9912003e3ce800f8f5a003e147800f802e003e3d2800f8016003e169800f97fe003e4e8800f8c3a003e14e800f984a003e186800f990a003e3ca800f8f56003e143800f9a76003e3d3800f83e6003e4e5800f82ca003e0b5800f8652003e71f800f9ca2003e4da800f8542003e476800f9bc2003e02d800f90ca003e4e4800f8126003e4ed800f9a86003e144800f8642003e2fc800f9a9e003e027800f802a003e000800f81be003e188800f84b2003e177800f97e2003e603800f8342003e514800f9a6e003e6a5800f9ace003e123800f9a8e003e698800f8472003e06d800f801e015e02b815582aa07e609380248127273c049c4c9012702bc049c09303f318ac437405b939e016e476805b8022016e4ee805b8616016e141805b86d2016e4c9805b931a016e159805b838a016e247805b80b607e61fe81f9872607e64ec81f9927207e60fc82ff8d6e0bfe52e852285e7272c179c8ed05e70044179c2f305ff275417fc2b505ff28dc17fc72505ff228c17fc9db05ff274417fc28905ff17d417fc1b705ff279417fc4c305ff17e417fc9d305ff022c17f41b793a206de2fa81b7920206de49d81b7927a06de3f781b785da06de45a81b7906206de0db898285ff273c17fc88105ff25e417fc36d0d7509de4768277946e09de4ed8277939e09de4ee8277943609de13b82ff8e862722179c9cb05e723b4179c9cf05e701fc179c8fb05e725e4179c98105e70bb4179c85f05e708fc179c6bb05e718ac179c36d05e7088433342d393aa0b4e0b3855484830904169c819054728544e9427791da09de0088277932e09de185827793e209de15e827780b609de42f8522802326dc008424f97e209720c6c5f3031b0db40c6c39d108504ee48e813b915204ee45a813a82ff06cc0574093812605fe4a6897a82ab133c0aac8ab01f9024e04989ce82a7253c4bd414b8072009209fc9d1027f06d44494129915204a645a87f681df0d4c077c06b085502be26480928097012c1a94093812602be30080af8be602be1d180af8fce18da049c63501271bfc3f3407582e2102a020c9dd00830ecc4d040218f12274a00fc129003f165c1084011939e004600f80118b4600460208011802200861d9802193ba00864e78021948a1c1a008c0750023272c008c7f500230044010c23f0043007c010c0410043273c010c5a300430084049c21101270c3c0574021803e00864e580218fea00860088021847e0086049802193a600862ee802193a200864d380208127007c049c9cf0127168c049c09301df22d4077c8a90a01024e03a80939396024e3fa80938022024e11f80938042024e00f8093832e024e077809393a6024e0b6809393a2024e48080939282024e0b6809394ea024e049821081df272c077c01f01df0104077c9cf01df01d4077c5a301df1fd4077c01101df08fc077c02101df275c077c21101df0c3c0574075939601d63fa8075802201d611f8075804201d600f807593aa01d639180758b2e065a008c0210023007c008c01100eb272c03ac04100eb176c03ac5d900eb172c03ac9d500eb04fc03ac8a900eb22ec03ac8b500eb22fc03ac9db00eb273c03ac07501df248c077ca9b01df1e3c077c5a301df03bc0a5c1e9029712d40a5c9d10297052c0a9c3a502a727440a9c01f02a721940a9c9c902a7027c0a9c19702a705e40a9c2d302a723240a9c58d02a720fc32f414b93ba052e0a9814b812e052e50e814b8746052e1b2814b91ba120a077c5a301df14044e94075939601d62ed8075808201d603a80ef896a03be4e880ef804203be4f980ef92ee03be48080ef81de052e4ee814b90ca052e4e4814b813e0552077c04101df272c077c5db01df01d4077c4b501df0084077c9d101df2404077c01101df052c077c9f301df23a4077c6c501df273c077c5d301df0c6c077c43901df2724077c0ef02ff17fc52d4075939e01d609f8075939601d62e98075916a01d6454807593a601d61de8075808201d603a817f93ba05fe29c817f86362a9a0a5c13f029722fc0a5c9db029722ec0a5c3930297007c0a5c0410297052c0bfc45502ff025c0bfc9dd02ff21940bfc9c902ff027c0bfc58902ff142c0bfc3c102ff0a241fe414b8042052e4e5814b8bb6052e008814b827e052e01e814b93a2052e480814b939e052e45a814b9152052e00f814b8fea052e4e9814b8e0a052e0a5813a827f010409fc9cb027f174c09fc011027f273c09fc9f9027f272409fc09f027f172409fc9dd027f007c09fc13f02ff16f40bfc5a30e0d04fe187804080db239c280402193ca008600f802180820086010806d88aa01b6187847a80430104010c9cb0043274c010c9cf004301b4010c8b5004322a4010c3bd004322fc010c9db00431fd4010c13f004308fc010c17f004300840c6c9c9031b01d44d0417f861e010203ac9d300eb22a403ac8b500eb129403a406d802201b64e5806d939e01b600f806d808201b62d1806d8c6a01b6383806d861e01b209fc9e5027f272c09fc5db027f04fc0bfc80913a504fe00f813f827e05fe45a817f915205fe4e7817f8b46140209fc9e5027f272c09fc5db027f04fc0bfc80913a504fe020813f8022) (ReplayFast.packedGroup 6 0x2464e48091861602464ec80918872024604880938d6e024e110809394ba024e310866a8123272c048c01101230c2c048c9d9012310e4048c06301230d1c048c0ff01231adc048ca0701231784048c99514b901ee454884280ab1fec02ac8bf056d01160088045860e01161648346806f1bb451140358bf2276a007c011001f003c01ac9cb006b273c01ac045006b168c01ac579006b276c01ac289006b00d401bc9a3006f279401bc5f9006f0c8401bc055006f022c01bc037106500d60088035806a01ee4e5807b808a01ee007807b939e01ee2d1807b8af201ee4ed807b851201ee4ea807b856a01ee392807b80f602460458091813e02462fc8091939202464fc8091897602464548091916a024631f80918a0202464e98091896a02464e880918746024646780918402024632280918c9202461028091823e19a203dc03500f7272c03dc04500f7003c03dc9cf00f7168c03dc57900f7276c03dc28900f7275403dc2b500f71c9403dc19700f700dc03dc9e500f71aec03dc97900f725f403dc8e7119100de00880378bf200de1908037915600de0278037806e01ee03d8091919603fa022c2d3006b273c01ac9cb006b01fc01ac9b9006b003c01ac10f006b049c01ac035008b027c022c9c9008b0114048c23f012312ec048c2ed01231d4c47d4045802201164e780459396011603f8045806a011615d804593b601161448045813e01164e48045814a01160518045801e01160878045937201160fb8045872201160db804587ea01161fb8045815601163c680458132011625d80458ada011616c8045932601160488254806b003c01ac9cb006b273c01ac07f006b043c01ac127006b26e401ac011006b065c01ac035008b15e4022c5e5008b276c022c7b5008b1cb4022c289008b0824022c66b008b165c022c6bb008b2794022c97d008b17e4022c465008b1b4c3494035801e00d64e58035939e00d603f8035821e00d60cb8035808a00d60938035937200d65358035823a00d60fb8035825600d60db8035806a024e4ed80938722024e1fb80938782024e4f280938b2e024e3da8726806b272c01ac9cf006b01fc01ac00f006b043c01ac127006b29ac01ac9c9006b00d4049c4cb13b900d64e580358ff600d64e78035937200d603f803583ee00d60db8035801e00d60878035824e00d65358035825600d60cb803582f200d6185803582d200d64f280358b2e00d63938035948e00d60e3803580ca00d60e98035806a024e05c809382da024e5508093842a024a01ac03513a5074e13581d3908e074e0e9878c838f234c0e3c0ff038f071c3a241b780fe06de4dc81b7943e175a095c9c902570a34095c28902570a0c095c9db02572774095c7fb025712f4095c7330257139c095c46f025704ac0dbc665036f12ac0dbc8a7036f22cc0dbc2330a3d043e4dc810f8022043e0c8810f8332043e045810f8576043e4ed810f8512043e2fc810f93ca043e2cb872c81f3251407cc9470545024e4e480938e8e024e4bc8093950e024e2d8810e806b28d4541400f91da003e007803581f200d64ea80358aaa00d615a80358e4a00d64e58035939e00d60db8035934600d6497803593ca00d63488035921e00d6261803593f200d64e8803593a600d64e48035813e00d601a80938126216a0dbc9cb036f03e40dbc9d5036f00440dbc9cf036f23b40dbc2b5036f003c0dbc443036f1a440dbc1b703e723ec1a341b7851206de43f81b793b606de3fd81b7899206de4a081b7816a06de46789808277163c1cc40f9939603e64dc80f9801e03e622180f9880e03e647680f9802203e64c680f993ba03e64e780f980fe03e625180f991f603e64bc80f9869a03e63b380f9905203e64ed80f9857603e627a80f981f204ee09d81b7833606de09388aa827726e409dc241027700dc14940df8ff6276a007c8ed001f0044007c00f01bf037c09dc9d50277155409dc2d302770fac09dc2b50277273c09dc7250277272c09dc1b70277268c09dc9e50277130c09dc1ed027700d409dc08b0277027c09dc5f9027713044e4403593a200d64e98035939e00d60088035934600d64f2803583e600d609380358d7600d645580358af200d6335803592f600d60a9803593b600d611080358db200d62fc8035827600d6001803593f200d64b280358c7a00d63048035939200d60218035874600d63fe8035886200d6113803593ba00d60158035861600d601a80fe83e727440f9c9d303e7273c0f9c9a303e727940f9c01103e7066c0f9c96f03e706cc0f9c13b03e702bc0f9c9f903e7276c0f9c5f903e700e40f9c02503e729540f9c60103e704fc1b641b793aa06de15a81b78e4a06de45181b793a206de0db81f38bea07ce4f281f3898607ce4e981f3862607ce4c081f385da07ce153874e82ab0e3c0aac98b06a5037e4e580df9372037e47680df81be05564e7815580fe0556189815585da08fa06fc9cb01bf26e406fc8ed01bf0c4c06fc97901bf260406fc2ed01bf18ac06fc93501bf217c06dc66701b722d402dc81713d5015e41e805790b210ca007c011001f272c007c2f3001f26e4007c2d3001f273c007c00f00af027c02bc9c900af17fc02bc9f900af219402bc74300af22ac02bc87f00af278c4ee400f868a003e179800f9372003e678800f9346003e4f2800f8022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e159801f804e007e1d9801f81a2007e4ee801f831a007e2de801f8cce007e0ad801f8e9a007e0f9801f8c96007e110801f93a6007e18e801f8102007e18f801f93ca007e0eb801f803e2012013c011004f003c013c091004f22fc013c9db004f0c3c013c87f004f0acc013c34b004f22d4013c041004f29ec013c393004f100c013c8ed004f01b4013c9d1004f01ec013c40f004f273c013c3fd004f268c013c9e5004f00d4013c31d004f123c013c02701250246007809188ea02464e5809191da024600780918806024601d809180da02464e88091874e02464f28091927202460108091939e02461878091816202463008091831a024604880ef93ba03be2de80ef90de03be40489d281630c3c058c6350163114c0e24041801e0106201804191da0106036804193a2010603d8041881e01060088041939e010618780418f16010649d8041917e010643f8041920201064ed804186960106159804193ca010618e8041816201062ff8041939201060fc8040816301b4058c9d10163003c058c403016323b4058c93b01632404058c9e501631e2c058c8bb01631104058c011016321fc058c30f01630d2c058c34701630e3c058c40f01631034058c0d1016304a4058c3fd0163123c077406d804201b64ea806d807601b64e7806d80da02c604f80b1939602c64e480b193f202c62ff80b1915202c645a8a9080db0084036c03d00db2794036c9a300db23b4036c00f00db100c036c02100db00f4036c9e500db272c036c3a700db22a4036c9cf00db12d4036c9d300db0c3c036c47500db09dc036c5bd02b500864dc8021801e0086079802180da00864e8802181620082036c0f300db01b407ac9e501eb003c07ac6fb01eb1cb407ac0951395008607980218022008601080f5801e03d618780f5832203d609380f581ea045645f811590fe04564ed8115856604560ae87c481eb00ec07ac00f01eb0c3c07ac63501eb034407ac9cb01eb114c0e240f3939e03ce01080f3801e03ce18780f388f603ce2d180d080db0624036c0f300db003c036c45500db274c036c03b00db0044036c02100db0c3c036c19100db049c036c0f500db0d1c036c34b00db1204036c06d022b0e4c08ac8bb022b03441fe406d807601b631a806d902201b626c806d80da24d207ac28901eb276c07ac579139503ce4e780f3804203ce00780f3861e03ce23d80f38b460342013c237004f07cc013c693004f0194013c4e7004f13ac013c7f7004f03d4013c127004d00864dc8020816307043dd4021802200860078021861e00864e78021836e008605880218f160086220802193960086201802191da00861b3802193b6008643f80218566008649d8021871e008642f8021881e008623a802188d600864c3802187fa008643d802181e6008608a802186da008613b8021928600862de8021930a0086437802183e600864178020822b24440e340f3801e03ce23580f388ea03ce00880f3861e03ce43f80f3868e03ce45a80f3880603ce20780f3881a03ce47680f3939e03ce4f280f381de03ce47080f3879a03ce1de80f3929a03ce3ff80f384ee03ce4c280f38ede199a068c3b301a3114c4ee403b85a600ee4dc803b81e600ee068803b823600ee4e4803b824e00ee4e7803b801e00ee4e5803b822a00ee01d812b939204ae008812b801e04ae187812b899604ae09581d393ba074e15981d390361fb20c4c1d3139503ce00780f3939e03ce06880f3831203ce08d80f3939203ce33180f3824e1c1a068c73101a3273c068c9cb01a30344079c09f01e71eec079c9c901e71744079c5ff01e703cc100c87f08dd03ce00880f3801e03ce18780f381e6080603287068077027c01dc9c90077273c01dc0110077003c01dc30f00770d2c01dc84d00770a3401dc9db00770aec01dc4bd00770a0c01dc9dd007716f401dc2f1007721ac01dc5fb0077212c01dc03b0ccd074e04f81d39392074e04581d3814a074e4e781d38022074e00781d3861e074e2f681d392c2074e1a581d393b6074e14681d38576074e25e81d38506074e4ee81d38b7a074e17881d390d6074e2fd81d39096074e01d866681a30644068c73101a3074c068c9b90163028c058c9cb0163027c058c9c9016312ec058c5710163273c058c5ff01631eec058c5d10163003c058c403016323b4058c01101630c3c058c78b016324ec058c367016321fc058c1810163276c058c34b01630acc058c0f301631cbc058c06501630014058c07d016302c4068c4af01a30344100c24304031d04100c9dd04030ecc10f41d39372074a0fcc5bd03e7199c0f9c70703e718040f9c3bd1485074e4e781d3801e074e20181d391da074e18781d38f16074e1b381d39176074e31881d393b6074e4e581d3838e074e2e881d386ea074e0fb8812838f13d40e3c0650e0d04ee4e9813b82ee04ee0ba813a836f270c0dbc8bb0f1505a604a847a823b23a408ec82912f1043e150834481731a741a24035802200d643f8035917e00d2055c52b13a502464e5809193f202464e48091802202461858091850602464ec809180c602461598091812202ae35880ab8d5602ae07f80ab84c602ae2b581b281270044049c9dd01270c2c049c52301271d0c049c9c90127018c049c0ff0127009c049c5f10127049c049c50113a502464e5809193f2) (ReplayFast.packedGroup 6 0x25627384c681170b64045c8110ae1020616c8081902215b2010c021139d01ee4c889e480cf1884361404181de272a010c00f004317f4010c00f00430084020c04100cf285c033c8bb05710106007804191d601064de804186260106020806780ce01ee282807b89ea01ee03d80818e5a0206040808b8cde022e2d7808b8c56022e350808b8d9e2612040c00f01031b34040c6d301031a84040c5b1130901ee007807b8b5201ee2d2807b8b5601ee337807b8d4201ee36c898480cf003c033c02100cf23ac033c04100cf26f4033c31300cf01ec033c9cb00cf2794033c4f700cf1bcc033c37100cf276c033c83d00cf208402bc0650e0d01060078041804201064758041937a010618980418082015e4e9805780ce015e02b80818e360206040808b81160256469809581fe02564e5809581ba025627b809593b602562f0809589da02564cb80958b7e02564bc8095948a2772045c0650e0d02060338081801e02064758081937a02061898081915613d202bc06700af003c02bc8eb00af26f402bc31300af1cb402bc057010322ac27a40678082019e0108067801e019e4e980678352019e4758067937a019e1898067813e019e4e580679392019e0c280678116019e27b806793b6019e033808180f60206426808193ca020645580818df602062bd80818e3e1d72033c00f00cf0084033c9bd00cf23ac033c9cb00cf13dc033c9db00cf0294033c18500cf0104033c9d300cf06a4033c31300cf1cb4033c07f00cf0254033c84d00cf076c033c06701031a04040c99713b901060208081899a272a020c00f00830084020c8eb008326f4020c35700830b14020c04101030204070c46101c32794070c31301c301ec070c73909e9020600780818b5202062d280818cde020636686a080f7272c03dc5ed00f713dc03dc84d13b50106020807b899a272a020c00f008326f4020c021008323ac020c3570083015c020c3130083010403dc4f500f7019438340578b521c1a020c00f00830b14020c55b0083272c020c1850083022c020c0a5008313dc020c5d70083276c020c8a100832584020c041109900864e580218042015e007805780ae01ee2fe807b81e601ee4de807b84ca01ee2ed807b8f6a01ee455807b810201ee070807b89ea01ee156807b904e01ee201807b87da01ea070c09f01c32724070c8bb0a05008602b80218042038607980e19396038600780e1937a038618980e1868e03861c080e18512276a02bc9cb00af26f402bc05701c30994070c5db01c31cb4070c55b01c3059c10b408190620206187854e80af003c02bc02100af03cc02bc9bd00af0c4c02bc34d00af0e3402bc057010317f4040c00f01030374040c6a101030384040c08101c720f4071c6cd0cd5038603287068103003c040c4f5010303dc040c18f010302040704057801e015e2fe805793a6015e094805781e6015e4de80578042015e1898057871a015e1a680578a0a015e071805782ce015a094c0f30253274c094c9bd02530084094c31302530e34094c34d025310cc094c0e30253019438340e3801e038e27a80e381c604a60c780e08043003c010c021025317f400840f588ca2612010c9cb0043008407ac9bd01eb03d4094c2650253176c094c3af025326ec094c9e502532744094c1670839045635081158d9a19aa07ac00f01eb17f407ac00f01eb03cc07ac9bd01eb0c4c07ac0dd01eb008407ac6a101eb26f407ac70701eb19ac07ac68101eb019407ac6cd01eb277407ac83d01eb0a0c4f1402193a600860798021937a008616a80218626008615f8021859600864ed80219396008601080f5889603d60b3805681b3036407ac9d301eb05f407ac6a501eb034c07ac71101eb0b1c07ac2970e2500862b58021801e008643e8021804203d603280f593fe03d6462870680230b54008c811002300444ed40e385f6038e07180f681e7003c475402181fa008607b8021906200862c380218616008617d8021804203ce04489c881df13cc077ca5f0a0d02c62ea8878812705f44e940918d6613ca03dc97900f7261403dc36508f501b6372843a808b20c4022c47712f1010638f8041886a279201dc1cb02fd00864ee802189ce1dd200fc637003f18d400fc6010cf5004645e8634801f0044007c00f003f0c3c00fc2ed13950046008801f8076007e4e7801f801e007e187801f803e008601080418116010604f8041939601064e480418bfe01062bc80418f8a276a013ca7d00f500864e780218042009e2d18026806b268c15b40278076009e0078027939e009e00f80278022009e1878027804e00d64548035917e00d645a803590fe00d64ed8035856600d602280358f8a00d62298092804f0344013c0b113950086007802188d6007e007801f861e007e00f802188f600864e780218b46034200fc021003f275400fc03b003f273c00fc00f003f103400fc06d003f274400fc01f004f028c013c08b004f027c013c7bb004f272c013c9c9004f1e3c013c9f9004f17fc013c4bb004f0344013c393004f22d4013c8bb004f21fc013c035004f18fc013c571004f0ff4013c9e5004f0e8c013c6b7004f268c013c943053d007e007801f8806007e476801f80da007e4e8801f80f6007e207801f8022007e4e7801f861e007e020801f8122007e45a801f90fe007e48e801f8696)) (q (ReplayFast.packedGroup 6 0x27720e6c14f039b049c0e6c161039b27240e6c119039b04940e6c9cb039b0e240e6c0c9039b00840e6c9cd039b17440e6c635039b069c0e6c707039b13ac0e6c9dd039b08a40e6c517039b280c0e6c92f039b1cb40e6c197039b156c0e6c283039b165c0e6c13b039b27940e6c3c1039b105c0e6c89f07f9069e2b68932829b166c0a6c507029b05342b64161939605860108161939a05862e8816194a6058627181618a2a058625d8161940a05862a181618a0e05360a68160829f049c0a7c9cb029f00840a7c9cd029f17440a7c11b029f273c0a7c9c9029f21d40a7c4e3029f14540a7c543029f12ec0a7c507029f15b40a7c14f02c305840d341c79406065a0e2c9cf038b1c1c0e2c4eb038b0a0c4ee40c18fa20302066c0cd03bd070609381c1814628920c2c9cd030b20b40c2c5190ae505f64e6817d903a1262064c0c91371057e0d785b48277165c09dc9e5027705f409dc9d102771bb409d40c9830a032601080c9939a03260e080c9838a032641880c9905a032641380c9903a03263b380c993b6032616c80c993960326064815f842e057e264815f86de057e3f2815f916e2742064c1c101930084064c9cd01930714064c9cb01930b64064c81d019320b4064c4370193057c064c1850193101c064c40501930824064c811019303240e3c55d038f1cb40e3c243038f17a40e3c53f038f27440e3c1bd038f165c49f41c58806071647689788383100c0e0c021038327340e0c8ed038325e40dbc831036f209c0dbc82f036f1f4c4ee419f912e274a0c7c55b031f163c0c7c9e5031f1bec0c7c597031f1bcc0c7c71f031f0cfc287418982e227420c2c15f06ad05fe14183fe82fb05bc5244169939a05a62728872820704a4081c103099d05064e68141828205a60a381698a1228320b1c82d0efd057e010815f939a057e2e889ca82bb138c0aec5150a8504ae53088d48253273c094c4eb0ccd0486328863a823f34ec46c404591da011208ec5d1023b1d2c2dd41158de604562ea872c8223044408ac243022b067c506411182be04460b184f2820f1cac083c1ab020f057c27940ff897603fe02189c881fb05ec4f640fb93b603ee16480fb84fe03ee10c824a81eb088c23640f3897603ce26480f3939203ce4ed80f380860aba071cc2101c7147460440d993622a7204aca6111c5018e32b80638eee018e11389da80430084031c9cb00c7176c031c00f00c70374031c9bf00c70254031c87b00c71484031c06301b323ac06cc7f501b308fc06cc6a101b3217c06cc4fd01b31aec06cc17901b303d454240639396018e01080638fea018e0078063812a018e4e580638042018e06e80638bb6018e4df80638e5a018e290806381c6018e4e78063822a018e4e980638d42018e3358063821a018e08880638a26018e455806380c603664ed80d990f6036627980d986ba036611f80d981b203ce4e480f393ee03ce40380f392f203ce18c80f386ea03ce2758a1a81c7003c475409f93b6027e01f809f843a01da04ac9cb012b008404ac9bf012b108c04ac5db0f69018e4e580638fe62802010c9cf0043003c010c9cb00430374010c02100c7018c04ac30f012b263c04ac9b9012b23ac04ac93b012b0e3c04ac2b9012b272c04ac5fd012b290404ac87f012b1a8404ac9db012b01cc04ac347012b05e404ac2c9012b034404ac169012b197404ac47b012b038c04ac72d012b21ec04ac3c3018100864dc802181e600860318021861e00864e580218806008601080958ece02564ed809581a202560b4809583ee15e2010c0630043272c010c40300430c3c010c021012b05a404ac7b506ad008600780219396008606e802180c600860108095939e025614580958f9602564ee8095861e02563b3809593b6025604a809f81e6027e02b809f86ea027e04f84f481e7003c079c5fd139d03be47580ef857203be42f80ef839a0922031c06301df0e4c077c00f01df03bc079c2b901e723ac079c9b901e723ec079c2ed139503be4e780ef801e03be03180ef872603be1c580ef871a03be4ed80ef8812202a044c6f5011315d4044cc9301130b5c044c61d152d018e0318089811203be4dc80ef801e03be47580ef939603be52080ef93b603be14480ef91f60d1a031c08900c726e4031c00f00c723ac031c9cb00c70b64031c93b00c70ae4031c0c500c70374031ca4100c721fc031c9db00c70af4031c2c900c7273c031c07f00c723ec031c5fd00c70d74031c7bb00c713cc031c34b00c71a84031c72d00c72724031c0d300c70604031c6b300c7156c031c0ef00c72774031c06301e7041c07f4089939e022600780899396022606e808981f602260798089811203f64dc80fd80fe03f647d80fd8a8203f61d089da8113274c044c00f011317f4044c9cb01130374044c2bf01130b2c044c081011315ac044c5d101131c1c044c0650113047c044c089139103ce00780f3939e03ce2fe80f3939603ce06e80f381f603ce35080f38ce603ce4e880f381e603f608e80fd889e03f60c780fc823b272c08ec9cf023b003c08ec0dd023b020403f40fd801e03f611780fd8cd603f631580fd8db225ea07dc00f11d503de111867081e7106c079ca8313c903be07d80ef823a090a071c7d51275038609080a58762213a044c0f7011303f4044c2fb011102564e480958c16) (ReplayFast.packedGroup 6 0x4a2097c2d5151d047609e811d827204764e5811d840a15b2052c19b014b0644052c175014b10341e04029804200a64e68029918200a64e58029804200a64e680298ba200a64dc80298e5a00a62ad802983ee00a605280298052047608e812f814604be28b812f833604be0c8812f889a04be206812f881e04be09d812f871e04be49e812f8cba04be3188374823b272c08ec021023b273408ec5d1023b26e408ec0a5023b0474097c56d025f18cc097c09f12690476010811d939a0476014811d939604762e8811d8f460eb206dc0030b1d02a62a180a989be2a32052c029014b25cc052c8eb014b272c052c021014b2734052c5d1014b23b4052c029014b1d2c052c0a501530b64054c7fb0153276c054c39101532144054c9770ae5029647680a59396029601080a5939a029601480a58e9602962e880a58e5a029627980a58ada029631980a5813e029649b80a5812202960c080a593a202962b180a593a602964bb86e88053272c014c02100532734014c5d100531794014c9b9005320f4014c0a9005323b4014c16100532724014c11b0053036c014c9dd0053027c014c8e90053156c014c16700530474014c029014b20c4052c74b00932774024c5410093276c024c391009300fc024c0a500932104024c15900930b64024c56d00931f44024c62f00932744024c707009304bc024c3ab0e5100a64e48029823600a60b38029939a00a64e5802992fa00a623280298e9600a62a080298ae600a62dd802993b600a603280298ade00a61c88029807e00a610e802980520126319804981e60126052804982b20126024815585b205560aa8936823b008408ec9cd023b207408ec11d12f9036e4e680db8e9620aa054c09f015326e4054c9cb01531794054c16701530084054c9cd0153128c054c9dd01532604054c28301530584054ca3701532724054c9db0153046c054c391015300fc054c21d01530564054c84101530b64054c1f3015324d4054c85f0153219c054c3ab0153036c054c06501510476476811d804204764e6811d939604760d7811c856f15b415bc3cb0ab90ab65288248830f061c4ee415f82be2612154c7fb10b50a9e4e582a780421672151c9010547239c151c8e9054723fc151c8fd05470a8c150c38f054323ac150c9d1054305b4150c9b905430e6c150c1bf0543245c150c8e7054323b4150c02105432734150c2a1054f138c153c9c9054f158c153ca93054f049433d42a193a20a8647582a191da0a86150856285470084151c9cd0547274c151c6f305470ef4151c94711310a860938706853f273414fc4d10ae50a5e1e389e485271b1c149c0bf0e310a3634386c885172dcc145c88d16e10a164748285905a25e203dcdd500f70ca403d421993ba0866181821984fe086610c826c84ef353413bcd4b04ef1dc4698426592aa1162131c02114c500b61d9802c84ab26e412ac9d504ab059c12ac9d104ab26e412ac9d504ab07b4106424782f20662120c375139d05ee11b817b8eb605ea11fc86f047f273c11fc36d087d05ee0bd8948846711fc087422f82aa24f210fc2eb043f0cac14242158de6288a048c091126d039e27980e78fa2039e35980e791d224ea020c9cb00831fec020c04101cf22e407342058a1229b2100c4c90e4107e611181f9859219c2095c9cb0257136c095c537144d017e027805f80be17da090c1210255075e0eb89cc83e724d40f9c87f0ec5077e17281df8926077e35c81df984a077e18681df990a077e3ca81df8f56077e14381df97e2077e60381df9842077e28681df9902077e37a81df8f52077e51481df9a6e077e00c81df9912077e3ce81df8f5a077e14781df802e077e3d781df8016077e69d81df8f4e077e08f81df8002077e2c581df8fd2077e07582a882a30b9c0a8c98102a305444be41db830a28820ebc72b1091053e4e5814f8042053e4e6814f8ba2053e4de872c813f075c04fc9cf013f058404fc9c9013f027c0a7c5fd029f053c0edc9cb03b700840edc9cd03b717440edc0c903b71d2c0edc70d03b706640edc82b03b705d40edc9dd03b726e40edc72d03b7165c0edc9e503b716440edc55b03b7029c0edc4a703b704ec0edc41903b7105c0edc3c103b71d6c0edc45f0489075e4e981d79372075e4e781d782c2075e4e481d7813e075e06481d78eda075e4e581d78042075e4e681d78ba2075e39681d79456075e06481d78102075e22781d78a82075e1c589da83a71bcc0e9c9a90e59042e300810a813f272c04fc021013f273404fc09f03a720440e9c4c903a7276c0e9c38b03a703cc0e9c4cf13b9069e41881a7904e069e1a781a784ea069e03781a780fa1d6a04fc09f034f27740d3c021034f27340d3c14f034f272c0d3c5d1034f03240d3c74b034f20ac4e7409f829e027e4e5809f8042027e4e6809f8ba2027e064809f834e027e4e7809f82c2027e4e4809f8e96027e1c6809f9396027e040809f8ada027e04f87fa834f272c0d3c021034f27340d3c5d1034f18d40d3c1a703a700840e9c9cd03a7272c0e9c14f03a703243a541cd8fbe073629d8a5c829f273c0a7c127029f272c0a7c389029f053c0e6c021039b27340e6c127039b07340e9c4b303a727740e9c01103a7272c0e9c0f30f0107364e581cd824e07361c481cd804207364e681cd839a074e48f81d3899e))) (q (q (ReplayFast.packedGroup 6 0x2ee50b836a80bb28e415d404593a601160108045939a01164168045903a01161c38045808a0176051805d80ba02c616c80b1937202c64e580b1854e02c627980b18fa202c64e880b189ba02c603080b1818a02c60b681bc80c323b4030c8eb0ac5011616c8045917611ca017c127005f0824017c381005f0114017c061005f0fcc017c02f016322ec239402f84c600be418802f869600be159802f804200be4e6802f905e00be4ee802f937200be093802f80ba00be0a7802f86ba00be379802f93ca00be51c802f8b1e00be28d802f805e02c606280b191da02c6475819880c30e04030c9cf00c3049c030c0ef00c30184058c3f30163053c058c0a3016326e4058c02101632734058c71b01631bcc058c82b016315cc058c5bb01632794058c9dd0163138c058c6d5016328e4058c9c9016325f4058c37701630acc3ad4061814601864dc8061804201864e6806192e2018637880618dde018619a80618daa01864c2806191d201864e680618baa01862b6806189e6018605d8061853e01863c98061820e02c2022c381008b049c022c04500c30fcc03040ef917611ca030c02100c32734030c9b900c30454030c9e500c325c4030c9cf00c30e1c030c06101df22ec2394061804201864e680618146018618d8061866a018627180618daa01864e4806192fa01862c8806186ee0d42022c387008b0e04022c9b9008b049c022c3f3008b0d24022c347008b0114030c06101df2774077c33f01df0c24077c30301df23ac077c46901df0a94077c19901df2794077c02f0b1d01864dc8061939e01860228061804201864e68061824e0186081806189d60186437806188760186077806188d20186474806183320186051806180c20e66017839990560e6632983998b1e0e6638d83998e7a1caa1c3c021070f27341c3c82f070f240c1c3c28313b90e064dc838180420e064e68381939e0e0616c83818bfe0e064e48381942e0e061c383818e1a0e061c083998b420e6627689da870f01141c3c3f3068d0e06093838193960e064e683818fc20e063f783818ba20e063a58a0c829700bc0a5437f85b226921b8c443074d07560f681d583d207521b5c9c106d722ec04842b581ba1a820eac9cf03ab00840eac66d03ab00840eac9d503ab059c0eac00f03ab27440eac36b03ab274c0eac66b03ab193c0eac37103ab23d40eac3bd03ab1f740eac1d505690dc61b5837193a60dc6007837193a20dc633983718d420dc606e89ca86d7003c1b5c5fd139d019e033850686d303744e5413397ce04ce0998be884ef34dc13b435d8dda1e0a057c0af139d085610a89d4806f00dc4ea40e5827a03921abc8eb13010d36476834d880625fa1a2c82712f10cfe418833f861225e219ec56113950cd60108335939a0cd641387f8836322ec470410982ce042209fc1b1027d033606689d2829b16540a640e1870e0382062c2d901890c7e406800e863700843e440e5828a03920eac1e103ab0754277424f8c3a093a18cc72506331bcc1094105939e04164e98105902e041637f81058c8e04162cf81048627273c189c9d3062724dc189c9f5062723f4189c24306270814189c73506270744189c0d30627169c27943118ba21562162c2c5069d0c3e4e5830f92120c3e10287d0834f094c0d3c9c9034f20bc0d3c1a700450c2e010830b9432003a0c5c065031720c40c5c00f031716f40c5c62b031727740c5c18b0617266c4e543078c6a0c1e34d857685ff1d8423d42fb8b1e0bee11b82fb88c61442072c0e505f70a2c4e642f38e4a0bce0f4875085e30374178c00f05e32734178c50905e30814178c7e110b9037628b80dc85df2734177c82706e5037606e89cc85a705844e942c785b224d2071c79501c71e64071cc9301c73204071c61d01c7038c286408984f602265168088858b19c42c742bb864208da0fbc9cb03ef13240fbc7fb03ef18dc0fbc7eb14b907ce4e581f3827a07ce28c81f38fde039a0b0c08d0c7105564ea815583da084a01dc03b02ab268c0aac9e502ab26e40aac9d502ab26dc0aaca7d02ab27340aac15502c3059c0b0c74302c327240b0c08d02c305840f9c1f303ef276c0fbc0c703ef27440fbc1ed042107ce04681f3939e07ce05181f3851207ce19081f38bee07ce3ad81f385ee07ce4ee81f3827607ce26189d282c300f40b0c9d102c3031c0b0c9db02c30a2430240c79396031e3fd80c7917e031e26480c79272031e0638a5c82ab26e4336403b937200ee336803b937200ee4d1803b93ca00ee4ea803b82aa00ee497803b924200ee53e803b814600ee4e7803b807605861088161921e05862908161878a0586526848682b3272c0acc54102b302040ac4155925e05564d1815593ca05564dc8155936e05560518155939605563488155939e05564fc8155905605560408155939205564ee81558b220f6a01dc92f0077003c01dc9a30077279401dc9b7007729f401dc9b90077028c01dc4c30077274c01dc9cb00771e3c01dc2110077243c01dc6910077274401dc9f90077272401dc08d0077280c01dc591007704bc01dc1550077276c01dca09007705e401d409b85aa026e04d83ba82b325d4079415582aa05661af8159827605664ee815985ee111a09dc9cd027720bc09d4155939a05561ed8155836e05564ee813b92f604ee329813b8dbe) (ReplayFast.packedGroup 6 0x2761ed809d8c820276129809d86fa0276037809d8eb6027611b809d8056027607e809d80720276122809d8556027605b809d845e25fa036c4e30e0d01ae383806b804201ae4e6806b942e01ae4e5806b89b201ae271806b939201ae131806b899e01ae4ee806b8af201ae4ed806b851201ae035806d92f201b6036809d88ca26aa036c4d900db01b43354091870a08aa036c8e700db23a4036c97d00db2a44036ca8500db0884036c9d100db03e4036c35900db2794036c39300db08ac0d8406b899e01ae4ee806b8af201ae4ed806b843a01ae131806b875601ae1d8806b8cd601ae208806b92fa01ae142806b91ce01ae232806b844201ae542806b952201ae3af806b849201ae07c806b93a201ae021806b84c201ae1a9806b86b201ae04e844480c30184035c02113990186030806b939601ae2ed806b809601ae0b3806b805e01ae120806b84c601ae010806b899e01ae43a806b93ba01ae455806b939201ae3f6806b88e201ae0c3806b93b615e2030c16700c300bc030c0d100c3272c030c57900c3276c030c70700c30194030c37700c31ca4410404b8096018601780618192018647680618042018623b806188ea01864dc8061939a0186267806193ba0186030806b80d601b64ed806d850201b644e870680d72784035c36700d70b643eb4061939601860178061804201864e68061899e01864ee8061841201860b38061819201860c18061809601864dc806188d6018605e80618f16018626c8061916a2a1202cc63500b315b402cc2d90c81012e017804b82ce012e4e5804b8af2012e4ed804b8042012e4e6804b91da012e4dc804b8096016627689788097059c025c02f00970324025c9cb00970084025c9cd009723b4025c9b9009701fc025c2d900970dfc025c4d9009724ec025c8b500970114025c82d00972074025c30f00972744025c395152101164dc89788023059c008c02f00231e04008c8bb002300bc008c8ab00230084008c9cd002326f4008c16700230824008c7430023133c008c1c500232724008c9dd00230114008c2d900230044025c4d900970ae4025c937009724d4025c8e700971404025c38f00970a8c025c8ed00970f94025c3ed0097274c025c9e500971254025c05900971644025c8d10b1d01161f880458b86272a020c57f03b100be04f802f841200be017804182ce01062908041937201060108041939a01064e7804180820116418804584c601164178045905a011640e8045870e01164ee804585b20116141804586960116022804b926a012e49d804b9396012e153804b8c5a012e2b6804b94ba012e0c08204808b17fc022c9c9008b049c022c8ed008b11a4022c76d008b029c022c591008b0a9c022c0b1008b2794022c1d313a501064e780418bfe01064e480418c0201062f98041937201060108041939a0106093804180820116476804588d2011647480458eda01160cc8045814e011604680458b4201164e58045854e01164ed8045907a01164158045851201162cb804593ba01164f2804580ba011650b8045862a011627980458c5a01160488045926e01164e88045830201160308045941a274a020c9b900830084020c9cd0083273c020c985008325e4020c041008b0114025c935009724f4025ca1700971f5c025c9dd009704a4025c221009702d4025c33d0097272c025c5d1105501164dc8045804201164e68045872601161ce8045917e01161108045928601164ed804582520116333804593ca01162c48045939601164ee804580ca01160168045907a011605e80458502011610e8045814201161fe80459276011612680458462011617e804587820116166804580de05ea020c365008326e4020c02100832734020c2d900830314020c9350083217c020c367008321fc020c39d00831d3c020c9db00830884020c9430083274c020c589008304a4020c66700832794020c363008301ac020c04b00830194020c02d00830294020c529014100be4dc802f824e00be104802f805e01060228041808201b62a7806d930a01b605d806d80da276a05dc365017726e405dc2090177149c05dc8b9017725a405dc65901770e3c05dc8e501770f9405dc98906c501b6104806d824e01b6017806d808a01b64e7806d808201b605d806d80da032e2ff89c880db273c036c54f00db26e4036c98500db0d94036c9d300db0084036c9cd00db049c036c9cb00db20f4036c5d100db01b4065c4eb01972774065c283019717f406c406d930a01b640b806d8cce01b60c2806d82be01b6065806d844201b206cc02101b3273406cc37901b30ddc06cc72901b30b2406cc84d01b311d406cc161031d02ee4dc80bb841202ee09380bb805e02ee02280bb939e02ee02080bb930a02ee2a780bb804202ee4e680bb92e202ee2ff80bb939202ee01080bb939a02ee2ea80bb86ca02ee4e980bb8176036602780d980a603660bb80d9833e03660e085ba81770d9405dca1701770d5405dc2cd01770cec05dc18f0177103c05dc0a701e901061048041824e01060178041808a01064e98041939e01064dc804180420106476804191d60106234804180c201060cc8041814601064e8804182ee01064e58041854e01060a7804190ea010606c80419056010602080bb939202ee4f280bb93ba02ee4ed80bb814e02ee14180bb80ba)) (q (ReplayFast.packedGroup 6 0x3be4b580ef8b3603be05180ef832a03be0b980ef877a03be48280ef8fc203be05980ef93ba03be53e80ef93ca03be44d80ef87aa03be1c680ef8bbe03be48f82b681b305744e640cb91d6032e00780cb939a032e46089ce819323ac064c00f01932734064c9cf01932304064c9cb019323ac064c00f01932734064c0bb0193058c064c81d0193273c064c8e9019323b4064c0c901970b64065c7fb01971f84065c91901970814065c5070197032c06cc56301b3066406cc17901b318a41b040cb93b6032e4e680cb93a6032e39580cb8a86032e1c888508193272c064c00f01932734064c163019313cc064c0a3032102ee4e780bb808a02ee4e580bb816602ee47580bb801e02ee47480bb94fa02ee47680bb90ea02ee4e480bb819602ee06c80bb819202ee48080bb817603be05080ef8b7603be07780f589e603d63e880f5926e03d60d580f5928a03d604f80f583d6084a077c9dd01df0b64077c7fb01df2104077c39113b5032600780c99396032643a80c99392032608d80c9808a03264f280c981de032605180c98e2a032606480f583d203d6014821281df003c077c9cb01df21d4077c8f91391036647580d9939e036600780d99396036643a80d99392036608d80d991da036649380d98c6603662b680d981460642065ca7d019723a4065c8eb0197003c065c9cf019723b4065c9cb019721d4065c9c90197046c065c9d10197158c065c0bb01972794065c0cb0ab103461c780d1883624da065c029139d03264e980c9801e03264e680c98e96283205dc9d30177003c05dc9cb017721d405dc9c90177046c05dc9cd0177251c05dc1d3017702ec064c74b141902ee4e580bb8fc202ee02280bb939602ee05080bb842602ee1e484f28167272c059c8eb0167003c059c9cd016720bc059c8ed016705a4059c9c90167046c059c9cf01671d2c41540b1861a02c616f80b1986602c63e08c2080bb09fc02ec5f700bb0c0c02e40ab8ac602ae0cc80ab82f21b1a052cc09014b187428e40a181ba028600780a1939a028605180a18a2a28c203fc07f01432794050c1ed0421027616c809d9022297204cc9cf013317cc37f40978032025e3d880978926025e00d809784f6025e12e8097984a025e18680979916025e12f80979812025e61080978a1a025e64380978f3e025e3d68097851e025e24d80978f5e025e00580978942025e16b80979906025e3cc80978f56025e14380979a76025e3d38097823e025e0448097843e024e12f80938942024e16b809385c6024e14a80938c3a324a03fc9e500ff07b403fc011042d01be18b834680db19cc123406b839a272a030c93700c3239c030c90701550166030805980d6016600780598a2601662d9805880d7003c035c97900d72614035c31f00d71194035c06b00db2774036c073012d01ae030806b899e0162030c0210cd901664e68059801e016629080598a2601663358059939e01664e5805981ba0166350805980b201864e980618c9e018636c8061821201860c5898480b30c2c4e6402f805e085a02bc33f068d012e0b384be808b00a44ea404183aa084201cc4c9081100be10880118022273a015c67f012500464dc8011813e0046017801182ce0046008802b8af2272a008c16700230184008c02f00230044015c02100572734015c2090057012c015c4cf00572774015c06d00572724015c02b00731c1c01cc66b007300e4020c3e900830abc020c9cb00830b64020c83d00831364020c041008b18f4022c935008b24dc022c8e7008b1ac4022c501008b0a844e9404182ce0106030804184120106017804180220106025804180d6010601580418e0e01063358041804201064e68041899e01064ee80418506010603680419392010601c804193b6010610e804187d2010615780419396010603f804180b2010616c804189b2010607d8041850a01061d8804180ae010645a80418a020106090804193a60106022804189e60106020806f906201be40e806f82c601be1a5806f84ea01be058806f93a201be03e806f940601be0b6806f855607f2020c9d300832734020c97d008316ec020c465008101163138045804201164e68045814601162d680459466011606e80458a960116022806f8bba01be0bc873a80b3008402cc9cd00b300bc02cc63500b30164037c8b500df16b4037c75f00df08844be4039804200e64e68039805e00e64e58039854e00e62bc803993b600e602180398a5a00e645a80398ebe00e61108039930200e64be8039924e00e62d6856c80570084015c9cd005701ac015c4cf00572774015c283005701b4015c9c900571f8c015c70700570194015c2a70057291c015c02b0073272c01cc5790073276c01cc21d0073024401cc0430073086401cc52d007309bc01cc63f00730e4c01cc3fd007302cc01cc03900df0f6c037c24d00df01bc04cc099013b1d6c04ec237013b03f41224039939600e616c8039857a00e62b680398aba00e611b8039946600e6357818880570084015c9cd0057133c015c9dd00570a0c015c06d00572724015c7e300570a9c015ca4700570194015c9cb005715e4015c9db00571ca4015c21d00570244015c219005720c4015c26f00570274015c2bd00571d6c015c237005700ac01cc03901430aac022409d939202764ed809d843a0276141809d855e) (q (ReplayFast.packedGroup 6 0x546102815182fa05460c1815182a20dce1b489ce86e30dcc1b8c9a306e31f841b8c7ef06e308e41b8c7fb06e3276c1b8c2d906e3251c1b8c0d106e30dc4088437393460dce3f083738fde0dce11c83738ff60dce4ed837385b20dce4a3837383120dce068837383fa0dc64e7837186d225f21adc4d313a90d0612f834181b20d060f5823885b711541ad42c386820b0e16182da86d70ca41b5c86313c908ce11989e481530864054c83101510cce3ad868885eb22244e840fd85ea03f216dc2db06650da60f7836993ba0da61bb83698766090202bc28300ad0d9e4dc836781c6272a199c33309090d963eb89dc826f0da40404117826e045a1acc9cf06b317f411543558c6a0d562048355824e064215bc8fd056f23fc15b435384721baa1a8c905047109964e98265829e09921a5c1990697065c1a5ca03069709344e44345866a0d1612689c8867f07344e4433d827e0db219dc66106771b7c0fe433591da0cd634b80d3848e034e0bc81c6803b034c00e400f801e159a068c89501a10bbe00782ee812f034c04b409381a6024a04ec09d01a1029606980a480d701ac06840d9801e0362044c0d301110c3e18780d0823b047406841a7834e03420b1c16301a107ce0f980d0863f13b4068431b899e0342063c0c701a100ee007803a83ef07dc06843118622034209dc00f0275076e00781da8153003c05442f385e6034218bc34501a1057e007815e840b0814068402d805a034218ac6fd01a105060078140830b003c0c2412b82560342094c12901a106de0db80d082a305440684285850a03420ebc00f03ad05f6007817c829b053406841df81a2077e06981de85170a2c0684215842a034201bc03701a10c4e069851c84f7034c13d430b81a6124a0fdc0d303f50b9e17380d0860f128c0684301801e20aa16fc90b01a10b760078652859b1d2c06842bb86020342074c00f01d10ae60078372856f1cd406842ab8ea20342151ca5d01a10a860078a20853f28cc06840eb81d6034214cc00f1419086e10d80d0852b28140684279801e15ca137c58501a1098e3a180d084c313b4068425f801e21d212ec0d304f1096e069829884a71a54068424d8e860342120c72901a108e639580d08463003c27c422f86ea0342115c4cf01a1055e0078156843f136c0684219801e16ea104c3e701a107f600785b683df13ac06841eb905a03420ecc82501a1075640e80d083a720bc06841d1904e03420e6c4e301a107162e780d08363171c06841ab8b5a03420cfc51901a106562e980d0831f169c068418b8ba203420c4ca6501a1060e28480d082ff1454068417b8b0203420b4c59301a105862cc80d082bb165406841598b3603420a7c58301a104862be80d0822b003c2a14111801e16d2084c82701a1041e4e581078bd2141a082c4030141040e38e80e281fb143407ec2dd01fb30cc07ec7c1094103ee0b8819481f3049c07cc69b01f3066407cc56301f305e407cc9d101f3019c07cc557060d03d60b8819681c70344071c44b01c70344071c0e301eb17443da40ef835e25f2071c0d101c7004422540e191fa03863b4813e81a7003c5c540d1801e273202cc65700b1007600c801d893600763d8801d8926007635c801d984a0076186801d991600763d7801d8016007600d801d84f60076603801d98420076286801d990e00763cf801d8f5a0076147801d8f8e007604b801d81120076071801d801a00763d4801d8f56007600e80d19452034614380d184721f32065c1e3005d018e16c837080b3171402cc063135d01063cd804189c201062ec825a80431484010c16711dd003e010800f93aa003e007804180b201064d1804180822792007c8eb001d0326618830c816714cc1e7408b91d6022e007808b939a022e417808b93ba022e413808b903a022e418808b9396022e4e9808b93ca022e4a3808b91d2022e53e808b8506022e059808b94ca022e2e3808b8b9e022e2d3808a816723ac059c00f01672734059c81d0167272c059c9d301672794059c9470167239c059c8e9016729f4059c9cf01670414059c0b301930744064c3bd01930924064c5ad0193167c064c6e301931b84064c4f301931c2c064c7090193034c064c52f01931344064c24301930444064c8db019323fc2ef40b391d602ce00780b3939a02ce53e80b3905e02ce4ee80b3903a02ce47380b391d202ce47680b3915202ce05980c98b5a032634d870681172794045c9cf01170744045c667011723f4045c34701170d2c045c89b01170b2c045c08b01930c8c064c52f01931dcc2ef40b38ada02ce4e580b382b20c4a024c5630093280c2ee4045808a0126475804991da01264e780498196012605d8049801e01264e68049903a01264188049816601264748048808b273c022c045019303bc064c8eb0193003c064c9cd019302ec064c81d0193272c064c2050193239c064c0c901a32744068c8ed01a3032c068c56301a3274c068c96b01a3166c068c0a301a30654068c17301a30ef4068c90501a309ac068c1ef01a31f84068c39f01a302cc068c9dd01a329f4068c93701a30344070c0e101eb0e3407ac3b901eb091407ac3ab02fd03be06480ef93a203be47580ef91da03be4e780ef819603be2b180ef801e03be4e580ef91d203be4e680ef817603be40e80ef93a603be10280ef91ce) (ReplayFast.packedGroup 6 0x2be31680ae8207040c090c94f0243060c090c9cb02430624090c17d02430194090c14f0243253c090c1130243049c090c17f02432724090c0dd0243028c090c02d02430aec090c9cf0243061c090c02702431984090c4770243064c37541038226040e09381039396040e0c48103833e040e2f48103939e040e081812182220486032812183de048612589dc8227272c089c1890227067c089c113024304840c2c111030b040c4e74161939605860cf81618bd2058611682048243272c090c9cf024307bc090c9dd024304840b0c20502c30da402a4121939604860a281218fc2048629d812185460486090816194de02ba090c8b5024322a428041138356115a073c9cb01cf009c073c13901cf04f4073c18501cf067c073c1eb01cf23a4073c7ef01cf1f0c073c34101cf0194073c10701cf0864073c0e7022713cc089c9c9022703fc089c94d02271b74089c6df0227089c089c66b0227049c089c62d02270cf4089c02302271af4089c03b1281040e4e58103829e040e2f481038242040e12181038fc2040e15181038e2a040e0138103829e040e09081038486040e48481038bd2040e0b081038cce040e38381038dae040e31086ca804f003c013c9e5004f272c013c037004f040c013c1f5004f009c10640e786d2060a057c205015f2424057c7e1015f24e4057ca7d05e1009e4e580278446009e08980278052009e007802793ca009e04c8027849a009e4e48027804e02be03280af83de02be4ee80af815e039e2bc80e78cd6039e4ed80e78da2039e32780e78da6039e1ce80e78c7a039e31a80e78d5e039e35880e78746039e00380e791ce039e07381b5843206d627981b5906206d616c81b5830e06d61f480f281cf0194073c9cb01cf06ac073c24b01cf1584073c98501cf25ec073c11901cf24e4073c9b501cf00b4073c3c1143902be4e580af805202be08980af844602be01380af83de02be4ee80af80ca02be12680af824e02be2fe80af815e039e10a80e781ce06d601d81b5840206d608381b5862a092a083c9cb020f041c0dac7ef0ad9039e0f780e793ba039e03280e79392039e4e580e78446039e08980e7836a039e0f980e78bd2039e12580e78a82039e38a80e781ce09b614c826d820e09b64ed826d850609b616c826d81fe09b610e81a68497272c125c0a304970814125c201045b1f8415141b586de06d60da822d814606420dac541036b276c0dac369036b0b540dac31f030502be09380af939602be01480af822602be11180af804e02be0f780af93ba02be03280af849a02be4e480af836a02be45480af8c3602be057822d821608b60a9822d93b608b6051822d807608b6140822d843a08b607f822d8e2a08b6537822d81ce08b60f9822d85b208b60d38298804f0264013c667004f1c1c013c6d1004f193c013c36d004f0444013c115004f0e74013c1d3004f0814013c10b004f2774013c7e1004f29bc013c02705e1088e4e582238f1e00da10ac94d042b1b4c10ac36d0cd507de45f81f7916a07de45481f793b607de1b481f78e9e060e4bd818394fa25f2089c1130307272c0c1c78f006d04ae53e81f682270514089c70102271c0c089c9cb022705f4089c34102270194089c1ef02272724089c9dd02270154089c02d02270a0c089c30902270da4089c26d0227276c089c22d02271fec089c4c9022722fc089c75902271d54089c1130255054e31b815395260802014c9cf005300a40a9c9cb02a700dc0a9c1670cd9015602a815394fa0b9a0a8c1d502a3053c0fe403793aa00de4dc803680ab07540a94035830600d60cf8608801f272c007c9a3001f0854007c00f006b0dc401ac0e3006b251c01ac901006b1c1401ac03500ab0a8c02ac53b00ab01540a8c1510447276c111c66d044722fc111c16704472504111c6370447273c111c0af044723a4111c6a90447193c1a94151934605464a3815193960546151815182c605461a681518a6205460ca81519202054609781518716054616a8151889e054624681518d1e05464c2815191d220da02ac9cb00ab0dc402ac03500ab0a8c02ac16300ab14ec02ac00f00ab062402ac9a300ab240402ac93b00ab01540a8c8e902a3276c0a8c5e902a308e40a8c1fd02a3273c0a8c36905cd00d61b8803589aa00d64e58035801e00d60c48035832a00d64d180358aa200d60a88035806a088e31982238c5a17ba0a8c9cb02a313240a8c9db02a30a240a8c4bb02a327240a8c04302a3268c0a8c94702a324040a8c09d02a304bc0a8c1b702a329bc0a8c38b02a3092c0a8c34d02a327740a8c22302a3089c0a8c44f02a30f8c0a8c48d02a30c8c347400f86e2003e4e5800f9346003e4a3800f801e054638a815189e605460b18151853205464748984801f272c007c371001f0544007c17d001f0c54007c2a3001f05fc007c9c9001f268c007c947001f1354007c00f066f094c19bc9dd066f29bc19bc339066f0cdc333400f9346003e480800f801e0dce4a083739152056a007c8ed001f25dc0074151939605464d18151835605460a88373854a0dce4e7837386d226520a8c37102a3272c0a8c2a302a314ec0a8c15106e7276c1b9c1ab06e705fc1b9c9c906e703741b9c0a306e7268c1b9c94706e726141b9c8ed06e723e41b9c69b0af105464d18151928e05421b8c3711395))))) (q (q (q (ReplayFast.packedGroup 6 0x8e011806b83aa01ae0f5806b831e01ae0d5806b8fa201ae03589d0804722fc011c9db00472724011c9dd00470874011c28100470e4c011c03f004701a4011c02301c71d6c071c00501c722a4071c8b501c725e4071c28501c7060c071c66b01c723b4071c8eb01c7245c071c22101c7038c081ca9f0739008e45f802393b6008e4e4802393ba008e10e8023807e008e4548023916a008e01181038236040e31f810392f2040e14281038306040e301810391da040e4758103922e040e110810381c6040e1ce8103821a040e1b081038d86040e0d781038aa2040e2a5821881ff09cc07fc71707f900fe021803f807e18fa07ec36713a9038e13180e38a02038e4e480e38092274a063c8ed018d004e4e480138232004a063ca3b018f2a044bd40b1929602c60ea897a814b08dc052c75b11a1026e30e82f480df1fbc08e4029939600a6014806f80de026e4e8809b916a026e0f0809b8c46026e280809b896a274a035c50100d72a44035c9d300d71194035c39500d70d5c0244061939601860ca89ee805322d4014c3a30053272c014c627005300a4030c06100d70884035c18300d720c4035c16300d70bb415140618c4619aa014c8bf0053276c014c62300530da4383402780ca009e0f7802784022772007c027001f276c007c029001f003c030c9e500c3272c030c7fb00c31324030c2a300c301ac0304093917e024e09580c680c301bc030c8bf00c31324030c63700c31aa4030406f9372038a030c6af00c3058c030c7fb00c3130c030c2ab00c30814030c5e900c323a4030c7c300c31cdc030c3a300c306cc4e740378d5a00de35982aa804f00a4013c00f004f2794013c9cb004f01bc013c0af004f0a9c013c9cf004f009c01bc03700c326d4030c8bb00c30c6c030c70700c3130c030c63500c32774030c18f00c305a4030c36900c31594030ca6f00c301844bc4037939600de0578037832a00de1448037854e00de0378037801e00de4f28037806e024e049809b9c7e026e3b3809b9062026e04d80a58e0e029611580a5820602964ee80a594de2592049ce21012702bc049c2a7012733c4049cb570127272c049c53d01270b94049c30b0127093c049c26f0127006c049c27b01270294049cc2701270b84049c0b10127322c049c61d01270c4c049c02901272ffc049c0fd0127321c049c79f012701bc049c0ff012731e4049cc8101271e64049c32f01270a3c049c49b01270cc4049c00b0127273c049c7c1012730c4049c08901270cb4049c287012734ec049c7a70127047c049c1950127003c049c1850127003c049c9e50127272c049c113012702bc049c19501272134049c59101270a24049c5f701270a9c049ccf101272d5c049c53d01270b94049c30b0127093c049c26f0127006c049c27b01270294049cc2701270b84049c0b10127322c049c61d01270c4c049c02901272ffc049c0fd0127321c049c79f012701bc049c0ff012731e4049cc8101271e64049c32f01270a3c049c49b01270cc4049c00b0127273c049c7c1012730c4049c08901270cb4049c287012734ec049c7a701270ca4049cde1012702e4049c579012708ac049c1210127350c049c9dd01270054049c093031b0cac0c6ca29031b1c1c0c6c065031b063c0c6c369031b040c0c6c241031b39440c6c635031b0ec40c6c615031b08040c6c119010d0616618818597fe06161378185803606164e781858f820616172818586160616044818593ca061619481859bc206166788185845606164ee818580ba061618481859ca2061608781858242061600a81858126061604b81858656061665c81859452061625a81859a6e06163f481859922096a090c9cf02430734383411380de044e4e781139392044e0e6870681ff19cc07fc8eb0569039e0b280e783e20832057c9cb015f02bc073c54101cf1c54073c0e701ff20c407fc1d301ff075407fc1eb01ff277407fc10701ff08e407fc7d101ff273c07fc28101ff12ec07fc0ff02270454089c2d902272724089c06502270904089c0f302270874089c0ad02270ec4089c37d02271cfc0d340e7939e039e05780e78e2a039a037c0af00df01bc089c9cf0227044c090c71501cf039c14c4113939e044e013811386ce044e0378113815e044e007811393ca044e089812193ba0486094812182420b72089c00f02272794089c9cb02270654089c28902270c84089c9cf022717fc089c9c90227044c0c2c06f030b049c0c2c029030b28e40c2c75b030b06140c6c065031b0da40c6c201031b060c0c6c94d021506164e78185804e06161b3818580de06160578185801e06164f2818583fa061633381218c9e048636b8121807a0cf2089c8a9022701bc089c15b020707dc4e7406f815e01be4e5806f906201be0e9806f82c601be4ee806f850201be037810394de040e316810280df0a8c037c2d900dd040e0e9810393ba040e140810383d6040e0ea8103824e040e4e58103815e040e25d81038992040e07f81038c42040e4e48103843a040e4e78103804e040e08181138cce044e0328113831e044e0d3811385b21f42081c6010207058c081c1eb02070754081c64f02070ef4081c90702071b2c081c6830207090c081c7e102072174081ca7d031902be4e580af822602be08180af83a602be0ea80af93ba02be0b080af94de) (ReplayFast.packedGroup 6 0x191c031c18d00c72774031c39d00c723b4031c9e500c70e9c031c063038721c43eb41c1827a07060a281c18382070e0ea82988383053c0e0c1c3038307040ebc9c903af075411841c386ce070e4ea81c3836a070e4f281c392aa070e0a781c39122070e392802e838307040e1c7070387028c0e1c19b0387046c0e1c1c10387273c0e1c9cb038715e40e1c36913b506fe06589d4813b028c04eca03013906d61b3803c835326d40aa41a7934605520c9c14f03f906361b3818d93aa06360c68193829e064e4e9819383c600ba0c6c9cf031b07bc0c6c145031b05240c6c209031b04440c6c1fd031b06244e5411d829e04720c5c9e5031707b42924185805218fa0b4cbff011104c66038131981204c65ff813182620c4a08ec1ef023b051408ec149023b082408ec13d023b04740b4c18903f904de0c5866c82471fbc091c7e102470bb4091c23902d103ce1b382128187030c09140dd925603764988056807307bc01cc1d3022100ae015803986ce00e62618038805700ac06ec3670d2100ae4f2802b91d600ae01580dd81ba03ce09b80f3950203ce068897a81bb273c06ec5fd01bb1c1c06ec9cf01bb0da406ec9db01bb273c06ec5fd01bb23bc06ec02901bb0b3c31a403991d600e2066c0290c7d02166038c26807f276c01fc52d055d00e64e98039807200fe4e7803f8bfa00fe01f80859152021645f8085916a02164ed8085877a063201fc9d3007f273c01fc5fd007f00fc042c6a1010b03744e5403f939e00fe2fe803f805600fe335803f8db200fe0db897a8073274c01cc9cb0073037401cc9cf007317f401cc6a1007300ac01cc03f0073296401cc16700730d6401cc039010b2774042c9db010b03cc042c3e9010b0214066c3690a2502164e780858a26021633580858482021636c8085906225ea01fc3670cd900ae015803f807e273a015c02100570b64015c02b010b23ac042c3a7010b2794042c367010b130c4e9403f810a00fe339803f93a200fe010803f85b200fe015803f91d600fe01f80cd874e03364f280cd83da00ba042c8eb010b17f4042c6a1010b03744e540778d320b0a01fc36713a900ae4e7802b8bfa00ae383802b915200ae45f802b93b600ae2fe802b939600ae06e802b830a00ae0c9802b916a00ae124802b91d600ae350802b805600fe03b803f805200fe164803f857a00fe032803f83de00fe0e6803f86d200fe4ee803f939200fe02b803f843a00fe0d4803f934600fe01d803f93ca00fe335803f8c9e00fe325803f807e02160668085810a254a0c9c0770327272c0c9c0dd032717f40c9c8eb03270d9c0c9c6a1032719d40c9c4b513a106361b485b880ef17f403b418586ce275203bc8b500ef22a403bc50113a5008616a802180ee00864ed802193aa00860c28021939e008601480218042082a0c2c077030b27540c2c811030b29643364169906207f2023c0470385055602b89ce826f015c4e74135835e0862099c7a702671f1c099c7711a7104ae0598478812b08e408a4057812a015e02b812b930204ae4bc812b83d604ae0ea812b86ce04ae095813393ca04ce4a18133915e04ce4e98133939604ce12b813393a204ce2e08133920204ce0b18133848604ce49e8133805204ce146839c82570254095c367025704ac099c9d10267003c099c35b13a504ae04a812b86ce055202bc31700af25e402bc1eb00ad027619f811480af272c02bc30700af277402bc97900af015c04ec1d5013b04ac04ec9d1013b17a404e412b813e04ae4ea812b80fe04ae25a87b88243135c4e541138146044e386870681b718b4011409592f202564c08095906202560ea8095812a036e45a80db9152036e02d80db8e9e036e0c780db9396036e4e980db8046036e09380db8a42036e31680db85da044a04ac09501b7279406dc30701b7277406dc31701b70a0c06dc24d01b7272406dc97901b7075406dc83101b70a1406dc9cb01b7048406dc94101b724f406dc2d901b71f8406dc22901b70d3c06dc0db0485048607e8121812a04860958121871e048607e8121860e04864ee81219396048604a8121930204862328121824204ce4a68133816a04ce0078133826604d64e8813587be04d64518362826729bc099c2c70b8504ae4f2812b802204ae26189d2812b03f404ac121012b260404ac465012b25e404ac8af012b250c04ac9d3012b04ac04ac38f012b23f404ac901012b114404ac36d012b274404ac63d012b19ac04ac16d012b06fc04ac2b1012b077404ac135012b001c04a412b928204ae16c81b68243059c07e405b80b6199a08ec1ef03ad044e2b681138146044e0b08113885a2742086c9e5021b07a416d41039396040e2b681038aba040e0c0820481ff273c07fc1ef047d03f61b389d481c700a431f4077854e04da035cbe900d72f9c035c1330a8901a60f7806983b20442011c0230e0d009e392802788a2009e0f1829a804722ec011c8bf0047276c011c0fd004700a4011c39300470194011c1cd004707bc011c9c900472774011c28100470874011c9cb004700fc011c251004701a4011c023004f1624013c22f004f03fc013c187004f012c013c119004f0bf4013c63f004f1d6c0134023917e008e4ed80239392008e4ee8023843a008e1c98023807e008e03b802385b2008e4e5802380ca008e4548023916a)) (q (ReplayFast.packedGroup 6 0x7e04f801f80562752008c09f00232754008c02b0023027c008c0210023274c008c011003f069c00fc4c313c90046010801193a6004600f8011813e00464ea80118022010e473804391d2010e53e80439236010e02189ca808b272c022c4f3008b1f44022c163008b04d40c1404391da010e53780439022010e26480438976010e4ee804393b6010e4e4804383a6010e0f7804384a6010e02180458716011619a80458092011602c8045835a011610389e68043027c010c9d500430044007401f813e007e4ea801f8022007e00f8021801e274a00fc0dd003f0a8c00fc9cb003f027c00fc01f0043069c010c4c313c9007e04f801f93aa007e008801f91d2007e2f4801f836a007e26189e48023007c008c9d10023078c008c4b50023004410b401f80fe007e00f802193a6008616c802193ca00860d380219346008604582a4803f274c00fc07f003f272c00fc0bb003f277400fc2d5003f276c00fc367003f275400fc9d1003f00c400fc021003f007c022c255008b059c022c057008b24a4022401f86ce007e4ea801f83da007e4e5801f85aa007e4ed801f887a007e165801f85b2007e018801f9022007e45f801f849a007e037801f8546007e4e4801f8372007e253801e80430a0c010c9d1004307b4010c9cb00430b54010c9db0043110c010c43d00430afc010c19500430c44010ca3900430d7c010c51b0043203c010c02101b322fc06cc96501b3049c07d40bb83a602ee09480bb845602ee0c180bb8dbe02ee19d80bb831200e203fc9d300ff02ec03fc0d900ff01fc078c9dd01e3074c078c1ef01e3060c078c66701e31b7c078c2dd01e300e4078c189139501fe1b3807f93aa01fe078807f834e01fe03f89d081e32744078c41b01e30d9c078c9d501e300c4078c8ed01e3239c078c8e901e324a4078c92b01e3113c078c38301e3272c078ca6f01e318dc078c2a301e319ec09540d993ca03664e980d9934603660db82a481770d9c05dc13901f901164e580458176011602280d99392036625e80d981e2036209cc9d50273274409cc1ed0273059c10640fd93ca03f60d380fd925603f64e980fd934603f6152808a81e30564078c15d0add004600880fc8197272c065c0cb01e302842a040ed86ce03b607680f19012274a076c36701db00f4076c9d1001d03a64e8800e8197272c065c57901971a6c2a040c5892e031624f80c593460312063c451005d01d60a28075827201d60a3807593ca01d64a3829680c70474031c20500c707bc074404786022772018c031008f0d9c4ea4031805600c61b380318062011e25a89d28063011c018c03100c705c4031c9cf00c701d4031c1d500c7053c031c94f00c725ec031c8ed01e1011e1b38047896a011e4e98047939e011e02380639392018e0e6806383aa018e0c9806382fe272a023c063008f0634023c22913b900c61b3803193aa00c603a8031800a00c611b8031808e00c64e480318062031e0f180c793a60152023c9cf008f0d9c023c9d5008f0734023c151008f032c4e9403180c600c6210803180ea00c60ea803186ce00c64ea8031827a00c64e9803182da00c6024803191da00c62028031818e00c64bd803188ca00c60ee80318a1e00c627d803181da00c6018804682a3053c0a8c1d502a3064c0a8c11102a306244e5413d80ea015204ec9cf013b02740784075939e01d60318075880601d60df807593a601d60a7807586ce01d64ea807583aa01d6078807582de01d60bc8075827a01d60a28075939601d603a8151872605461c5815193b605460e081518992054614c81518d3605460a8819784ca065e4b2831882a30e0c0a8c37b02a309140a8c9e502a3106c0a8c1ed040501d60318075880601d60a88075832e01d60bc8075838201d64e78075837e01d64e98075829e01d606c8075939201d60b88075831a01d64ee8075800a01d60e18075845201d20e1c00503870d7c22741c1837e07061b381c193aa07063c781c184ca01fa0a8c9cf02a306fc0a8c9d302a3018c0a8c40302a300140a8c0a302a305440e0c1cd038327240e0c75b038310840e0c2bf089d06fe1b381bf81962752031c36700c7018c0dfc1bf13a506d60ea81b5934606d64a2897c81c717fc071c50301c712ec071406380c60152078c19701e30664078c0a301e3280c078c33f03f9018e0c6806393ba018e0da806393ca018e03180f1861203c64e580f183aa03c204ec9cf013b065c04ec199013b049c04ec09d0383063c38340f192aa03c64e780f1829e03c609e80f1828a03c60e180f1853203c608880f1838203c614f80f1814203c616680f1843e03c640180f182e603c644880f1824e03c642280f181e2075e32381d78c86075e32781d7873a075e3bd863483870d9c0e1c9d50387273c0e1c78f038706240e1c0cb038709940e1c891038707f40e1c2470387065c0e1c1cd0387280c4e441c192aa07064e781c1829e07060c681c193ba070609e81c1828a070614c81c18462070608881c1853e070605081c1859a07064e481c180ca070610f81c182e6070644881c1824e070632381c18c86070632781c18e1607061ce81c18c6a07062bc81c18ef607064ed81c18ed6070613f87a080c7273c031c1b500c72794031c95500c7053c031c36700c72754031c1c100c7032c031c78f00c71b8c031c64f00c7) (ReplayFast.packedGroup 6 0x1b6117806d824e01b603680a383da0cf203fc19900ff06940c640718fc201c647f813a80cf274c033c3b300cf2774033c009139d011e6ac80c2802305d4008c119033100261158009824e0026015800982b200264e5800981c600264e4800980fe00262f9800982c600264e8800983de00260238009802200261c98009917e0026014800990fe00261ce80098c5a00264ed80098012019e0c280678b12019e033807191da01c603880a3825e028e05580a38d8e028e0f080a38ada028e08380a3814603e600280f992a203e611b80f9848a03e615e823a815705e4055c03b138901c64e88071939601c6496807180e202ae0f0855280e304a408340678056019e4e5806793a2019e1668067848e019e05580678d86019e0f080678a76076a023c02b008f0e3c023c901008f0434023c9e5008f01c4023c591008f103c0c840118022011e023806794fa04ea023c127008f00ac023c011008f23b4023c159008f272c023c0e3008f2724023c2cd008f0cd4023c163008f011c033c1e101f1011e3f0804783de011e13e80478cee076a008c1590023058c008c9d10023272c008c127002300ac008c0e300232724008c07f00230044023c131008f0544023c7fb008f276c023c185008f1624023c04700cf05e4033c03b1389011e0ac804782c6011e4e880479396011e30080478ff6011e4ed80478552011e16c804781c6011e4e48047808e019e0f080678406019e03382098d8608260518209840a08261d1820992a208260028209801208261228209846e08261be823a8407155c101c6af0c6d011e3f7804783de011e13e80478582011e2a682a0803f007c023410d821a011a0c5c18b008d07ee1b3821083f30d9c25a402b8056011a0fbc451008d009e0138046810b021411941f586ce0832073c04701cf0d9c07340e181c2011a017c02f008d07ce0178046812f00bc023405780ae025a025c04b008d07c61b384c283db0d7402341df80ae077a01ec3670079043e042810e83d3015c51441e780ae07ea0f2c855008d078e1b3873083c31e3c02341dd92ca011a0ecc3670985075e0f3804683971c9402341c786ce08420e1c8cf008d07063f28046837f015c12e41b9810a18520dbc05705d506ce1b3820e835b122c02341a386ce10520cec1e9008d05ae0b5804682cb0594023419b83c6011a0cbc1ed008d064e1b38212831b0d9c108416782ce011a0c2c305030b103c0fc417f8fc205fe484813a82c70d9c25a40cd819a18d200ec047003b015c00ecbff003b388400ec165003b0a4400ecc310039058647681618262058653f878a82bf061431a415d920204ba0acc367072d05463f08151921204c20a7c9010275051e480813a827b07944e74011802224f209dc011126d04e600889348263004449c412f802224ea07cc0f91395024e0088092825704ec4e7410782c2041a048c3b1012104a60ea815e80831314020410583a60b72005c05700170cc400540fd80ae03f63d7800a81f7015c07dc7a5001503c6172830a81bb1ec418540d980ae29a2063c0570d3d030e02b82e8814f090c053c7e11395027e00888c680eb279403ac9ad00e902564748298811b2774046c30909fd021671f80108103081404a407f82ee01fe046819a80e3163c038c59100e305dc0ce406f808e01be0158c7880b309ec098405786ce33c2023c36713a9010e01880438d1a272a01ac8e9034d008635c80218f7a008664480218f3a00863cf80219926008664280218c3a0086186802197e2021200fc725003f07b400fc2f3006900464e7801193960046023801193ca004600f8011802200861b3802193aa008601080438422010e3c78043832a010e0e280438362010e20180438e62010e07180439392010e021805782f2015e02b805993a601660248059818e01660ba8059839201664e880598526016638c80598b1a01663f680598aa2016629d80598a62016601480598c2e01664ee80598c6a01661aa805982160166104805983de01660538059801201662af805990c2016632b805985be01664ed80598c4a016616a8059825e016617c8059889e016603880a480af007c02bc01100af0d9c02bc9d500af008402bc73100af038c02bc9c900af010c02bc17900af011c02bc9e500af084402bc78f00af065402bc1c500af06c402bc18900af100c02bc1cb00af015c02cc0e900b3180402cc1a300b30164037c2d500df2044037c9db00df22fc037c63700df268c037c1b303cd01663eb8059889e01664ee8059872601661c5805983de01664ed8059928e016609180598992016606186e680af004402bc36700af008402bc73100af065402bc57900af276c02bc8d70ecd011e1b38047807a011e261804793a603a2010c021008f24bc023c011008f100c023c04700af041402bc69b00af18d402bca6f00af08ac4ee404786ce011e398804680430044010c4030043015c010c17f00432724010c02100b31a6c02cc57900b308d402cc38900b315e402cc02300b308ac02cc03f13b9015e0108047803e011e008804786ce011e4ea80478102011e108804781c6011e4e48047808e015e021805782f2015e3928057836e015e18080578556015e10c805793ba015e537856e808f0044023c01f008f010c023c403008f0724023c7ed008d010e2018043838e2822010c3670e61))) (q (q (ReplayFast.packedGroup 6 0x1ce07d807396ae01ce29e807381e201ce010807381b201ce09980738c3a01ce14e807397e201ce6038073984e01ce0648073990a01ce3ca8073818e01ce08f8073800201ce01180739ca201ce09d807382fe01ce0a78073861e01ce0fb8073920e01ce145807393ca01ce08780738cfa01ce00d8073811201ce18980738f7e01ce250807383d201ce16b807384ee01ce17180739ace01ce0db8073820201ce6b18073868601ce03b80738bc601ce0df8073847a01ce00a807385f601c607b8071919a01c64ee80719ada01c63b2808480db22ec09d4067805a019e0aa806791ce019e30e80678a7a019e5ff806796ae019e72880679862019e049806780da019e09d8067829e019e483806780ce043a036c02d00db273c036c09300db30c4036c15500db239c036c8e900db1874036c53d00db2ffc036cb5700db3944036c8a900db036c036c67d00db0a8c036c1df00db17a4036c1b5021d018e232897a8047018c011c2d90047273c011c06d00472794011c9a3004701cc011c023006b279401ac02d006b268c01ac13b006b23f401ac03500e3069c038c8e700e30adc038c07100eb274c03ac00f00eb274403ac03100eb090c03ac08b00eb1a2c1564073805a01ce4f28073834e01ce4e980738be601ce0458073834e01ce4738073934601ce4898073855a01ce1ce807391fa04ea036c06300db274c036c00f00db2744036c197031901a60aa806991d201a6489806983fa01a61a8836c80c70934031c02b00c5019e33e81de80c7018c4e4402993a200a60168029850a00a6187802986c200a6014813a80c70af4031c06300cf0b2405240638092018e0698063800a01064e88041805a01060ec8041831a01064f280418396010601a8a12807b06541a3402d807a00b64e9802d805a010601580418082018e4768063939e018e004806393ba018e184806388f6018e0f9806383920d2a030c9d100c300c4030c16d00c3090c030c71f1511010601e804193a601060208061861201864ee80618012273a020c2ed00830104030c12f00c3268c030c9e501d9010601e804193a601060fb81f2807b010401ec9db007b1fec01ec4c9007b018401ec8bf007b0a8c01ec02b007b032c01ec1b1007b071401ec1e1007b04dc01ec1e3007b063401ec1dd007b18dc01ec9cf007b049c01ec0bf007b180401ec06d007b091c01ec0e9007b00f4031c9e500c7251c031c96d00c71b9c031c1ff00c70384031c64d00c7045c3ab40418082018e0308063805a018e03180679392019e092822480c7273c031c04100c700b4031c06300cf0e14033c98700cf059c07140418082019e4e48067939e019e0f180e280c700ac03140418082019e0158063805a018e03080639176018e0348063939e018e1b48063939e018e38380638cce018e327806386da018e30080638132018e089806380ce018e04e806380c604fa034c9b5013d018e327806383f6018e19d8063832e215a020c02b00830184020c02d00830104031c18500c70a24031c06300d32774034c7ed00d30c24034c27100d3020c034c00f00d32744034c2b300fd018e4e7806386d2018e07f80639152018e08e806380c601a61028069831a01a6091806981d201a60cb806993ca01a647e8069934604ea031c8a900c71f84031c90500c704ec031ca7d026101060518041824e01060208063916a018e45487f68083273c020c19500830234020c069008305ec020c04100c7018c039c1ef00e701cc03ac0a300eb046c03ac11900eb049c03ac7f500eb00b403ac07501570774055c66b015708fc055c63d015712dc055c54b0157190c055c905015707fc308407581e601d61fc8075839601d61e08074811b01cc046c19f011b028c046c119011b049c046c195011b273c046c061011b00b4046c9dd011b0a04046c109011b0234055c06501570444055c239015702ac05bc3fd016f12a405bc3c1016f008c05bc07113c902ae4ee80ab850202ae1be80ab848a02ae05580b7861209c2055c269015702dc23d408d805a0232039c9cf00e70da403940a38156028e08480a28157018416640a3939e028e1b482b8813f20c404fc977013f0bfc09c407f8eb601fe07a823680e70654039c10904f1018603f806193ca018603080738ff601ce45f816080c3273c030c9db00c30da4030c06100e722a40ad406180fe01864f2806191da0186030807393a201ce4d1809e80c301fc030c9e500c3273c030c07300c300c4030c06101470584051c7e101470814051c0bd01472774051c1ef02450186018806193b601864e78061805a018645d8061916a01864548061877a018607f806193ba01861408061809601860718061939201860518061819a0186093806180c202ae19980ab85fa02ae0c380ab80ca199a030c26700c30814030c06101570c2415940a3939e028e31680a386d216e203fc03d00ff2744007406d801201b60e7870e80cf273c033c66700cf044c03f402d80ce00b64e7802d80da00b64e8802d88ea00b601680a38cce028e38380a38c9e028e01580a3824e028e1b680a38332028e13580a382de0ea2036c06d01470ecc4ee409d82f2027636b809c80ff078403fc6d1022901b64e7806d88ea01b6036807f814601fe093807f8bfa01fa051c22f139d01b6033806d939e01b60f7806d8cce01b6327806d88ea) (ReplayFast.packedGroup 6 0x2e35c800b8136002e5f8800b980e002e613800b861a002e642800b8042002e00b800b8f7a002e644800b8016007e4e4801f9ca2007e0a0801f92fa007e10c801f93a6007e65d801f819e007e06a801f81ae007e024801f827a007e06c801f8d86007e248801f84fa007e441801f93a2007e648801f8266007e1d1801f84b2007e03d801f821e007e3ca801f840e007e0b48046803b075400ec13512f900464938011805a004653e80118fc200462b08011840a00463a98011806200460ea801193a200464be80119296042a002c001000b00b4002c023000b1fec002c167000b249c002c9f9000b2724002ca7d000b0a24002c7e1000b0014008c3f100230fb4008c9dd0023170c008c03f00230874008c12700230b34008c0a900230534008c0ef0add00160e9800584a600160f78005807200160d7815680030004002c0050023004400ec9d3003b00b400ec9cf003b008c00ec01f003b04ec00ec289003b0074013c043004f20c4013c0690e0d007e454815a802300ac008c1d900232794008c02d00230554008c1b500230d14008c34b002305b40204005800200164e78005934600164da800593ca0016089800583e20012000c9cf000300ac000c023000300b4000c1cd000307bc000c9c900032774000c0d300030874000c27f00030004008c9b70023268c008ca7d002326d4008c9e500230244008c011003f001400fc01f012d00464f28011805600460088027833a009e1a5802782ee009e1628027919a009e418802780c620ea000c9cf000307bc000c9dd000309fc000c02b00030734000c9c90003034c000c023000300b4000c155000323a4000c02900030124000c9d100030004013c045004f0654013c03d004f0784013c1d9004f0634013c041004f0d24013c303004f2794013c1f7004f07945454001804600064e78001839a00064e4800183de00064ee8001805200060158001809200064e88001805a00060aa800180b2000601380019976000664880018142000634d80018002019e04980679176019e0368067807e019e0fb806787e2064a022c02d008b0554022c8e9008901664748059831e01660d58044804f00ac013c02d004f0554013c8e7004f034c013c913004f009c0c64029805a00a60aa802991ce00a64748029939e00a60158029839a00a64e4802981a600a64e980298052016611c805980b2019e489806780ce01c60f08071831a01c61558071843601c622c8071838204fa033c9d300cf00b4033c09500cf0154102405980460982014c9d30053273c014c1ef00532774014c27f00530734014c9c900530874014c02b0053034c014c0650053008c014c1450053099c014c059005320c4014c1d10053063c014c34f005303dc014c275005300a4033c07d00fd01664e78059805a0166489805982aa0166473805980b2019e4828067877a019e1b6866a80b300b402cc15500b3239c02cc9cf00b304ec02cc8a900b30ef402cc36d0cd5010e1778346803b062400ec02d003b055400ec8e7003b273c00ec17d003b081400ec905003b0ef4333401b92ce006e36f8110800b274c002c005003727440074019939e00660f7801990da0412002c02d000b3944002c9a3000b02e4002c1b9000b2794002c329000b043c002c9b7000b3784002c289000b3884002c9d3000b09bc002c0dd000b273c002c7c1000b32e4002c02b000b30c4002c06f000b008c002cb57000b003c002c24d000b00ec002cc93000b0954002c9c9000b256c002cbff000b1ae4002cc25000b0c34002cc85000b1e54002c0c7000b001400cc03d00330c4400cc0e700330d2400cc16b003301e400cc32700330c9400cc0430033003402b40059972001600b800593a600163e0800580320016644800581fa00160078005992600163ce800581b20016099800596ae00166f0800584de001606e80058a82001618080059a8600164ee8005812200160968005810e0016021800583d2001600d800580b20682000c9cf000300b4000c0930003350c000c53d00032d5c000cc3100030a24000c06f0003008c000ce5100030554000c8e90003239c000c001000b0624002c195000b00f4002c349000b3784002c005003b17a400ec2a3003b12ec00ec0db003b04ec00ec17f003b053c00ec1f7003b241c00ec28b003b279400ec0b9003b06cc00ec67d003b0ca400ec47d003b0c9c00ec1b9003b05ac00e4005805a00160aa800591d200164e7800580de00160a4800586d600160338005860600164ee8005876e00160d78104800300b4000c1550003239c000cbff000301bc000cb57000314f4000c0f100030084000c0d900031874000c29d00032fc4000cc070003309c000c0c900033214000c7950003031c000c11f0003005c000c0fb000304cc000c0930003350c000c02300033944000c295000301cc000c8a90003036c000c67d0003041c000c0e50003006c000c31300030224000c4a100031efc000c2d7000307a4000c2e3000309dc000c1b700030404000c1b500032794000cd670003358c000c343000301bc000c0e50003006c000c31300031284000c2d700030b8c000c1b700030014000c9c900030004038c10f00e301dc038c5e300e306fc038c23d00e30054038c071046d01ce14a8073939201ce016807382aa01ce473807391d201ce0378073802e)) (q (ReplayFast.packedGroup 6 0xd92003c8bf000f276c003c003139500164f2800583f200164e880059346051a000c00500032794000c9ad0003001c000c8ed0003002c000c14f000322fc000c9db000300044e5400b93a2002e0cd81c6800f2794003c9ad000f0574003c9d1000f066c01740058fea272a001c02d00070014001c8ed000706a4001c9cf000700b4001c005000723b4001c1a700072794001c155000726dc001c32900070a24001c06f00073944001cde10007043c001c003000f0c84003c24d000f017c003c0eb000f002c003c831000f0754003c1eb000f17dc003c121000f2d5c003c015000f30c4003c1d9000f274c003ccb9000f1f04003400b805a002e002800b91da002e0d3800b93ca002e0aa800b936e002e144800b8642002e075800b83b2002e016800b800a002e476800b92f6002e126800b8006002e0c4800b82aa002e0d3800b93ca002e4db800b8652002e144800b80de002e6f0800b9ca2002e087800b93a6002e65c800b80aa002e3e0800b9862002e00c800b93ba002e02e800b9472002e00a800b8d1a002e5ab8007801e001e02b800793a2001e5ff800782ce0c42001c005000723b4001c003000f274c003c02d000f069c003c9e5000f067404b4003800a000e4768003800e000e0ea800383d6000e0058003839a000a005c6670017193c005c64700170e74005c08100171f84005c13100172414005c36d0e0d000e0168003800e000e0e9800393ba000e4e48003843a000e002800391da000e0aa8003936e000e4188003815e000e0ea800383d6000e4e88003834e000e4f28003832e000e1448003801a000e01d800380ca000e0d580038482000e056800384ea000e04780038016000e0018011809e0172005c02d0017074c005c9dd00170014005c8ed00170554005c1a700172794005c9b700170c74005c00b0023020c008c0c500230f640d14003832e000e11b800380060046009801182e200460538011848a004621380c0801b0134006c051001b014c1684007805a001e002800791da001e0d3800793ca001e4bd800788ca001e00d8007815e001e003800d93a20036214818a800f00b4003c005000f23b4003c1a7000f2794003c155000f25ec003c01b000f005c003c9dd000f001c006c01d001b0044006cc31001b1f04006c055001b09bc006c465001b097c006cb57001b00ec006c0af001b2744006cc93001b065c006c01f001b03cc006c391001b2ffc006c02d001b0014006c8ed001b069c006c9e5001b065c006c155001b26dc006c329001b01bc006cde1001b3944006c10f001b0f7c006c165001b05ac006c497001b0c74006c325001b0c9c006c68d001b0034010c1d9004332e402b401f805a007e002801f91da007e0d3801f93ca007e0cb801f80ca007e618801f8f82007e02a801f84de007e144801f81e6007e00f8021848200861fe8021919a008600983c0803f059c00fcbff003f05ac00fc165003f00b400fc005003f23b400fc1a7003f279400fc197003f055400fc9b7003f0ca400fc06f003f378400fce51003f043c00fc3ab003f01ac00fc3d9003f0d8c00fc497003f0e3c00fc31d003f0c9c00fc131003f1a3400fc7fb003f350c0f3401d916a0076454874e800f00b4003c005000f23b4003c155000f006c003c017000f2774003c97b000f0044003c065000f2534003c055000f097c003c9c9000f069c003c9e5000f001c00ec08f003b049400ec241003b012c00ec099003b1d3c00ec2f7003b0e7400ec01d003f233400fc75b003f052c00fc201003f009400fc153003f041c00fc033003f187c0dd401d805a0076002801d91da00760aa801d936e0076144801d834e007619089e4803700b400dc005003723b400dc1a70037279400dc1f113a5005e0aa801783a6005e0f7801792f6004600d8666801709fc0964005939e0016011800580020016002800b8fde002e3f0800b805a002e130800b8306002e0fa800b8396002e0f2800b8386002e0e0800b8486002e4e8800b801e002e4e9800b83ee002e0ce800b910e002e4f2800b8746002e47381a6800b059c002c001000b00b4002c7f5000b1f84002c7ef000b0014005c18900171594005c02300170984005c0110017249c005c9f900172724005c15f0017049c005c785001718dc005ca7d00170a24005c349001700f4005c8e7001700ac005c97d0017005c005c01d00172774005c1ef001702ec005c05b0017274c005c61b0015007603c801d8606007602e801d93ca00764a3801d855a00764a1801d93a6007630d801d83ae018200bc003002f090c00bc05505a500460aa8011834e0046496801193ca00460b3801183ba004600b801193ba004602e8011800600460088242802f04ac00bc1d913a5001600080058fde00163f080058fea0016016800582ce0016002801782aa005e0d38017925a005e4f28017802e0076180801d93ba007600e801f8486007e001805c803b075400ec13512f5005e01680178ac2005e102801783ba004601880118162004608589d0801701244e8400580020016011800582ce0016493800593f200164e4800594fa001648c800591ce001601580058fde00163f080058fea00166f0800598620016002800b8022002e180800b93ba002e6b7800b8122002e130800b805a002e00e800b8486002e037800b8516002e06e800b97fe) (q (ReplayFast.packedGroup 3 0x4e30f8013877a004e3a78172802300c4008c03713a1003e4e5800f8002003e001800f93b6003e264800f8546003e2f4800f8206003e18889d0801b04ec006ca7d0261002e474800b83d6002e000800b800e002e4e5800b801e002e001800b833e002e4e8800b93b6002e2a0800b917e002e264800b8622002e098800b82ce002e4e7800b92f6002e4a680b4800f274c002c1d900030004002c9e5000b272c002c947000b274c002c007000b0014005c7fb0017000c4ed4001939e0006000800b800e002e4e5800b806a002600180de80030004004c00700130014004c2d90013273c004c009001703440c140098012) (ReplayFast.packedGroup 2 0x8003805a272a000c001000700244e54001800e00060008003800a000e00580039396000e001800d93b6003645f800d89920036151800d801a003e1c7800f8302003e11c800f8022003e2f4800f8166003e007801393a2004e0d68013832e004e0a18013837a004e2bc80138c6e004e4e780138c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200100000000000110102000000000100020002000000001120100101000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200100000000000110102000000000100020002000000001120100101000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200100000000000110102000000000100020002000000001120100101000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 32, 44, 53, 56, 60, 97, 113, 128, 169, 176, 184, 188, 236, 249, 253] 0x2200100000000000110102000000000100020002000000001120100101000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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

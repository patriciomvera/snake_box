import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1c5)) (.fork (leaf 0x1aa1642a853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x2022043e871) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629c51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219431825) (leaf 0x105603262))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de3446788f)) (.fork (leaf 0xba1542681d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x6a054)) (.fork (leaf 0x10f18d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc2d7e23c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1ce1dc33827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdfdb824c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1922a444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12363f272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb9d6c236)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x133836))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d439835) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xce19431823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc9d8c240)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x128820)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1aa1742a815) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61bc3582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb5d64234)) (leaf 0x1ca2d4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ca1a432825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd5da4246)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f821) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x640a813024043084)) (.fork (leaf 0x11018f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107145) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe25bd24e)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21642a819) (leaf 0x12d82a))) (.fork (.fork (leaf 0x760d419823) (leaf 0x7)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1131e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d88a)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1131ed)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619c31843) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcdd94242)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10e1dd)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43685d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xe75c738c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1aa15429815) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x20220438841) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61b43582b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11a804)) (leaf 0x15a2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba35462855)) (.fork (leaf 0xda1a432845) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14227c1081f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x79072)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4581300)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf61cc35863)) (.fork (leaf 0x13e25c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21642a819) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x125643274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbcd722e2)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1a433863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xea1cc2a835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x1c61ac32863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xba1340e80d)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21a432849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe65c5388)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x19231c62889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19422825) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422644b889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x124898)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x12620c09803)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c436869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c658c7)) (.fork (leaf 0x104159) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x5602c)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da39471865)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x114a27)) (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12689c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe619c31823) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x122814)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x108153) (leaf 0x1298a2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xaa14c22815) (leaf 0x12a824))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61b435863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1c62cc51883)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xca18c22825) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xe618c29833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x73066)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc35867) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc357f2fc)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101d9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b924c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107131) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19623445883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbbd702de)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc32835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c2344678c9)) (.fork (leaf 0xd619431843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x19222424809)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1d439863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x104147) (leaf 0xcad8e240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21a433849) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe5dc4250)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2582b) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb6d66234)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b432825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c851) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11518f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd219c32849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe2dbe37a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4e01c)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239471865)) (.fork (leaf 0xda1942682d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbfd782ee)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1a433827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea1942a835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xced96242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1181dd)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c678cb)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe7dc838e)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xb215422815) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d62234)) (leaf 0x16a2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219422825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15a29416825)) (.fork (leaf 0x13e2644b893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a473869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x610a212422843084)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea39452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102145) (leaf 0x11f80e)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13583a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12781e)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1da1b435865) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbdd742e6)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1bc34867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0xe619431823) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x16625449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678c7)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021f43d86d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b232462889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8d6a236)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d439835) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c32863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x18620c21803)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021c436831) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x120810)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a433829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c124e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc21742681d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11e80c)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce19c31827) (leaf 0x110619268))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235462895)) (.fork (leaf 0xe61ac31823) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x104169) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb0d5a2b2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f871) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe9dcc252)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xba15429815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c871) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61bc3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb255d2b8)) (leaf 0x1662ac51883)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xea19431845) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd259d338)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x72064)) (.fork (leaf 0x11318d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc357f23c)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2844f88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xdfdb836e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba56d236)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0xea1cc32855) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66851)) (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101147) (leaf 0xca58d240)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea15422815) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x116a2b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb6565234)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a473869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4346)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e859) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11218f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe2dbe24e)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x760d419813) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbf57723a)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1a433847) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdcdb2362)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde13c1780f)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xce595242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1141dd)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1642a815) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12622c41803) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3184b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x1ca2a4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca1d434865) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d416825)) (.fork (leaf 0x117195) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de33c6584f)) (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2102202402803004)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da39462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc4d82302)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0x1962ac45883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbd5732e4)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219c31847) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xe619431843) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239c63867)) (.fork (leaf 0xf61d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212423809) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21c434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be35c678c7)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x104151) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x202384688a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb8569236)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d439855) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14620c11803)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c436851) (leaf 0x13065927a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc8589310)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21a433849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe3dc037e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678cb)) (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x5702e)) (.fork (leaf 0x19a2744680d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea394718c5)) (.fork (leaf 0xe21bc35867) (leaf 0x128649276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x102169) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe95cb252)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438861) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb355f2bc)) (leaf 0x388590aa14c29051822)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123816)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239462865)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc3d802fe)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141d9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe05b9370)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15623c45883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbc5712e0)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619431823) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433829) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe65c5250)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1aa15422815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1d432845) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x620bc1682b)) (.fork (leaf 0x13225c4a889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124818)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842c821) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x11620c05803)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437851) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xd219c32829) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe35bf24e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a3144684d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x4f01e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc05792f0)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12681c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe619c31843) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcf597242)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x103153) (leaf 0x129822)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb5563234)) (leaf 0x1ca2b4528a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1941a825)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xd55a3246)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d18f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021e43b839) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12789e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x85)) (.fork (leaf 0x15a2444688b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0xfa1b43584d) (leaf 0x125e44486))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11d80a)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1a433827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xf21d42a835) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac33863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcd593242)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21a432829) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb956b236)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d439855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xce19431843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x120890)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c1380)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1742a84d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5d03a)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11e88c)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1bc33827) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc33837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235462855)) (.fork (leaf 0x1c61cc35863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc29833) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x107169) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x2022043f861) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0xea5cd252)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29221dbca3511ca1ad21d3ca3b030a150c0fb437787060dda0f6c8a103da229a1d2c18509850e8e11382d4874322a457788a683f707ec51d439d801226d45048a28873327545244397925624b41104395941a29221c9c46f072317142c6438f91ee23fc52a438d8b8e28f21c3c8b1070d0e2e46f88d914a90e1e45a822486f31af451a43778702087a1baca3d0b8a0dce056828686e30494093822286df2aac3c4436d947a0a4454a828c86d702b451e436987de0fb410f4367889e23421b1c3cf07aa088a1b0c247082e101c045435f9d923b62161c2c31a410d4e1618d1e86970b0c68e43498586346a1a2c2c31a3109b61368c2e868709b4616434184da30aa19ec26d18510cee1368c2685070a0c61043378506307a198c28318390cbe1418c1a865b0a0c60c4285850a300a195c28518010ca61428bfe864f0a145fe4325850a2fea191c00b17e50aa61548ba086430aa45cf431d85522e7218dc2a9173506260c48b8085430a845b8431985422dba152c2a516c509ce1528b6084df2d4c137827316890c5e1378b40862b28bc31f430f94620d8217fca2d06950be63fe8a4285ef233457a88d085df23a447e88d085d30df429042e191fa232a16cc2470cfa19c208ec11d146d0b0e68a80011a2d07de0fb8a3a857b025404542bb875600f41d942ad96f22dec153c687014a2902142cbf704922fe2141cc15182e061e51d8187147909fe6028a8d180d09c66188c33037706ec51d426d98460934612426997c62f845db8a871771002e5d2800b05020aa45ee826917222e845d8800b055206245ee826917be2f145e38bb717722eb45cf82ad171d09a65e78bcd170e29fc5c4400b85760af41548ba305022e541538b8505422ddc142826d04e209fc141826900163b5c76a8b068017002c58a426984d22c8a141c283165909fe13f8b3a84e309c45a5426d84da2d6a142c28516d10af65d28bb485770aa4140818917922f2c5db8bb9174a2ec45d08b93055b2e045bc8a7916f509be1378b2f04662cc2137c26f16650aa65cb824b17310a060c482a71705062615482ad050209cc1378b5516ae2d3c5a18b45167e2ccc0c48b30855b0a945b242a985422dca153c2a7054a0a145b342a785422dd2152cb5d00062d7a150cb6b048e2db2142c26d05022d62136c27104da2d22138c27f04e22ce213fc28304fe2caa141c283050a3b547698b04850b002c589428384d22c82140c26d04e62d1a136c27104da2cda138c27f04e22ca213fc27f05023b4c7688b028503002c588427f84d22c7a139c26d04de2cd2136c27104da2c9a138c27104e63b447678b0084e7002c587427184d22c72137c26d164a09bc1388ecd1d962bf2138c00b161509be1348b1884db09b41378ecf1d9a2bfa137c00b161909b658d826994622c5a005ca2d161100260048ad10015099e0048acf001509960048acd0015094e0048acb0015093e0048abf0015001e0048aaf001500160028a65000d09360028a63000d092e0028a61000d000e0028a5f000d00060008a5d000509260008a5b0005091e0008a59000508ce0008a57000508965198a2f14a1088e5188a2d149d08865178a331499087e5168a3114950866512800a8417287c0054207942e002a100c9bd001507ce48c800a83e3245400541ed9036001a0f5c7eb000507a63f3800283c71f9400141e18fbe002a0ecc731000d075e382800283ab1c0400141cf8dfe000a0e5c6f9000507263528006838f1a8400341ab8d36001a0d3c699000d068e34b8006833b19bc001419b8cca001a0ccc661000d065e32f8006832b197400341938cb6001a0c8c659000d063e32b8006831b18a4001418b8c4a000a0c4c623000505d60038621000905ce003861f000905c6003861d000905be0038619000905b60038617000905a600186150001059e001861300010596001861100010586001860f00010576001860d00010566001860b0001054600486090015053e00486050015053600485ff0015052e00485fb001505062fa8008827317bc00441378bda0022098c5d7001104be2e9800882271744004410d8ab60022084c5590011041e22b800881ef115400440f386f20012077c375000903a61b9800481cf0dc400240e586de0012071c36d0009037e1b5800481bb0da400240cb86ce0012064c3310001031e1968000818b0cac00040c3864e0002060c325000102fe1908000817b0c7400440bb8632002205cc317001102de18a8008816b066c00240b383320012058c1970009029e0ca80048123064c002408f83220012046c18f000902260c68004810f06240024085829e0002041c14d000102060a5800080ff032c002407d818e001203cc0c5000901de061800480eb03040024073817e0012038c0bd000901be05d800480db02e4002406b81120002034c0870001019e042800080cb020c00040638102000202ac07d0001014603c8004809701dc002404980ea001201ec073000900de0388004806301bc002402f80da0012016c06b000900ae0348004805300b4000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe76482839c8667000419945fb8492054a20cc4191481107620e8a40883f107c52044238846290222cc24f08b110862108a408ac3093439a40f981f228d2081c103146903ee07d8a3481fb03f451a4101820228d2019c233006507f60fe8a3a84a7094c2b041f983f228ea2fcc1dd147101ee001807a8bef077c51c45198a32291a28ec51d148d146e28d8a46863f0924383428b851628f2146c28d14790a261448a3c800f001c18f428f851e28f2290c521148d17d64aa8a428be3255c52145ef8eaa28e22f6c74f147117663ab8a388baf1d4451c45d592b2290a2e9c267144517460048a288b9f274452445cd929e290a2e3c9db1491170e4eb8a488b83274c524411b823628da08cc119146d163e2c78a488b730b4451f42d385a628fa2dbc6d3146d16d612386708b631b3c51b45af8daa28da2d6c6d1146d16ae3d38a3e86531e8c51f431d801217e2152c329063a2fac5f68be317c209a42d5831d17d609a45f08be317da1b8c5e78bd3177a2e9415245ab946a04b45e68bd3177a2e94152431d863a16ac2d6831d174a0a945df8ba70636144c138831904e6151c18b8b3d14d62cfa2d6c31d17722ef45d282a48b572edc5de8ba50549169e113830505ad169667284d319c5120e6ec84831bb5168e51f87bb0915076e0ed8a388b3f238417b459b8eca0e1a2cbca3b036a05fc0fb459391962bcc468455b948e156c28e43c18782290a08fc11f146d151e2a38b5086430c8474e459186423a6a18ec31d17b109c61388b7c8a27144c5c54589808201441d643d79b120f5c6c545879bb222dc6ed4585920228da2bbc3ab01ca0eb22bac0050445159e67d828319f115966638ca31955158e6c488631b15157e51a80fb150203e22aec7b50f49156e41a88ca8ab306142654557876629a41d74553810602040fb406180c2192c51b454d948e11cc28fc5430779111e22382f683ff07fc51d4517830228ea1dec51f156e145a1c8c38b11a10c8e1c88a48862728d40818a6901fd0c3e5078307947a0a5414742858a960694291428385060a141898a3a850b1f3451b4283947e0c1c51e428182d6125213fc42f116e2902136c2330c5905ae0b583bd1471062626584c301c62054187400b84fe153413682830542304c142800b174a06245d6832304d22f02005c32304d20a045e28bdb00162fd22a6c1b1187909fe6288c4f0a9a30fc13f8c408a9b0a84607833706860cae0d88c3a85430cac2a6831d17b60a841408bc68a9b2fc418e8bd7179a2f3c5f78be315122f8218ec2a117862e94152c26f17510a861378189175d09be18e854d0aa60a84152854704dd154e1388b7e8a9b144c5c645478a8e28dc5a6864b169d151e5a68061169d14f668380071a1114e66a280051a8d14de6a988351aa914d670589031c1114b62968a431cda26b4737452d947239b429c8e6e8643290c74c84eb1d2d0ab675c82671d750aa676080091d850a060c48bb30552144c1408b9083130c84156827103110ab62898b8e84e32de41568a3501422dea0d8cc31036230c41388a3f0e7630ca0d8ca39186606c4523452b9a6e205469c4529853209e4293c09d013229044708a34850f0a1c51e4515844220c446542b9996e0ae465c4513970e02bc5c4450d97c22f8c37986f10449142e6c18d971b3236246c58d7d157635d2171cce305c63392283c2250496088a280c4d5149113ee521895515d2255a27cc3e707ba088a27ac539057513ce51e817d09390a461488a3c85d3291c2a082e889e313ac52144ef8b262922276ca39035a14c40ee41bb83761cec51f44eb93da16ac52444e98dba089226cc295052e0a6c11183d90962294a26bc2290456087a26ac9e9123a276a269c7bf05e228e2268c9e914851306292852f14a512f640988aa84f729ec13d44b9852e058c13e44b786e2088c01f8104896b16bc14d8278896314941ed83b2895f0a5c114815704f901860308a3a895b035406b821e894f11f423d821e894329043fd88dd13d21282252ca41112e2ba444c41a7946e1b440d386ce89470d8c1d644a19126290224fc9511485127614b828e81130a1c146808909370a64111449985be0bd43d244979ca22624729449584ee29d413d4493899a2a4c2634491947a162c2bc8286891f36bc43c8db0891b1d843b38a54891728fc39b87730f4912261d38a3c890f150428e44858f761e92241c8bb11720892240ca9103f911fe16087a888db075c110446b98da320a234ccb7053a32e2233c8ab15ba2292090c121146d1196523846f0a82116a231c89b14811186523846f08bf150c22d42cd859a28fa22ec7370e1e1c1a22dc517148d115e74082531d05105e472841688ab204c50688a088a728dc091c30b024511460918a36889f24041d040af815e1a5451b44459b56370221dce15049e385a208cea3082110a655e8594882f20a446944138f5228fa1fdc3fb1d5910461fd8eaa881f260c4c08a54881328245018a54859f28fc1678aa50595101650487cb14510ffe50683fe880716a4116859287ff204c45043fb9d4e099475443cb91ca20a41e543f78eea1dcc11043eb90520efa1f4c8fd11510f2e48388ce878728145058a54876f28d43dd83b687831fec4f4895085970b2c51f43bf91fa23521dec719148502be0578a3c85ab28fc18482d487770b5451f43b98b22)) (q (ReplayFast.packedGroup 6 0x175c0cc85d8868738dc7248e5884ff09fc111432b8cd2144c1fd8625065610441a146dd992a32aa28cc519148d1b6652385430da11b5e1c38225100e22aa36ac6790b69163e2d4858e8d9f1b3c52346d38d2616d2368ca470372116a367c1b90a96116a366c86f10da2952364ca430a6228e438b89ad0be10d1e17c8347148118363fa860c8337290c2f886a1032e066c2f646c78a62010c1d546c585162a4414646c3947215dc33f85f88293069422f41478292051c52946bf86522b8c2ff46bd86060b5a35dc74d0e9613ea35cc7390e6e088235bc283015e16c235ac1810bf5067e0ad819f0bf513d615d84f50d5b26b451c46ab923e248411046a78fe21812352c91f0d1500de01b804902011a8e10f84d702a51a864c2898704491a7e346860a8d3b06e40d28a390376121234dc47508de290c34cc9eb0b8115be51d8687074d13ae2b784ea8147028c153c2a714691a5e14183030bfd1a5651c820900820772240ca3b090207ea347c5a909d713ac2e0468b8fe6183228cc519153a1482343c2fd061a294a342c7c90f66181a201c4031491090e1228243043d1a0e1418303065111e623c8477043d19fe1028209044519de04f841a89d713ac521467394720bb40ad81da8ce300e40de80328cdf249449382208cdb249440686048cd7238c2218a408c8736d46e7462b9b6a3722313cd8f1b45188e18c8d788c4335946bc453d9aca35fa29bc53d0a6d187665e8cd28c3732f466c46199922329a30bcc9119590cee19d8c82836306c462f4615988a317a2aec1b118b114ae6228c58868b0cbc3118d90865f0c643108d7a863314ac18c832f068a34aa295c52b1acd0c662a383190c3a33aa2a3c5470c3633522a3c5470c3232fa2a3c5470c2e32a22a3c5470c2a324a2a3c33b0a8e321219dc32d067631ba196c1b1065a316a15ec24700260da415e41b1864a06c46234507837228fc0d281bf0aba28e21eec3e710d221c41ee85068bd319e412387710d2619c222ec249124e1dcc22e45e78fae1a2a2aac9b9126114d64dc86428a5b287446244ff943623c227ec55509fd0d462aa8350887317a427e43658bd210e21afc5e906c90d362f3834c84df09bc315427384de2f4c139852d17d10c96137832506be2f52190c5350641115e22b86268cd314d431346679c9e397a332ce4d1cbd198e7278e5c8cc3393472e465f9c5638f232ece2b1c75196e6fc834a8cb3375c6f546579baa37aa32acdd71bd1194e6ea8de88ca336ac6e1464f9b5a370a326cdad1b81192e6c28d9a8c8f361c6cd46419b0e367231fc3411ae114e629c8d728587337c161463d99c20b0a30fcce10c3d18ee65a8cc88c7332cc6644635996a332a319cc8b1939002e0058c7a8c5b002c63c462b97a60c92137c62b04de2eaa315cba7177d0aa675882a886873abc15443379d623ad2195ceaf1d690a861508c62862f0a84630400b8542002c63242a5862e3122150c62b06560d0c19b82a505423042315c317189918a618b8c4a85533acc15443fb9d4a0fea190ce950641189e74983208b233a442c846259d1e164222bce6b08ad14d673484568a27399428943539cc60d4a1a5ce0706950d2670283488877380c21d85351c1d10ee21d8e1a8c4735dc310c52b1ac50d0669983408a7334d41a0433d9a620cf2198cd2d066114de694832e8a570d1429b85391a4e14ac69d45398a72352229bc5371aad0b0e67a82c28c3f33dc161432799e60c9a2b3ccf1064d0c6e676831a8a7b33a418c43458c3a0d1429e8ce70ace33f229ec53d1a151876668861b997618666528617991e1856640854798d60cee62b832d8362310a192cbe704e506c629681b106760cb46048be5064906c60d88c348a5b2f441afcba7177509c659f8270855b2cf413842a986be0aa41568ebe85530aa4763435f86be14b41568ebc8a5b0aa4762445788ae39fc2968e7488af115c74445138a2639f42968e728a27115c743435386a639ec2968e7086a7115c742434b869614d4709434b8876387a1a4c3490a6a38421a4c43b1c390d061a083490a56350a1a4c5391aa10d0629b8d5e867b0cf41a0852b1a810d0629c8d4e867b14dc6ae433186620cf42958d3e867b14e46a643318a6e356a197c32f066214ac69e43318a72352a197c5371ab10b0e161832f0ace3412197c53d1a250c9e1a983270ace340a193c53d1a210c6e1a5831b0ace340218dc53d1a1d0c661a483190ace33fa18cc53d1a190c5e18b8341054a30341984317836230e2139c273067a0cbc1938c0a84e706c461b42718636144c138831904e60c5c2a346138c72011451a46119cee151473c460f9bfe37f43078dfd088637fa307c8e31481136614c84d88113022451e4153849206d40bf81528c1b0004418880f0fd9182e12386770ce1022e12380cf015a022a25cc7a3147d09ee14b816304f612e2268c33914820be4268889489ab1354524449d947a05e424e4609941a283c1d28a3c880b00242024385870a0b821deca3f05be0e8a1c9ca4913d624944e942d987262922168c3bd148d0b363b582d883bf28fc1668a9b05a1077651c81dd1516077a303c7a7147d033612580cc8b2b1654524458d8b1a292220dc41b1481181600087ec8c07254c52145f3800a2092133c2670be503fe07f8a348c031ad451a45ff8f5228fa2fec7a5147d) (q (ReplayFast.packedGroup 6 0x5ac51f80ef1482290c4c1898100061a840fe82f681df088c07380ef05ee19ac47083b3076228d435680450bae1e543d9839d071509463da86b90bf907f633588e1146a00fc0fe86a704b209442af41fd947e28dc342838b12121f2c465818d034d04be3c88a3a81ef290c0518a410afa15cc2c180f705f21fec01785fb0a12144426184cb01be139c11182bb0cd60bda07bca4113d207f421b8157148222dc52088dd11c228d433589e9002e118c0b580f3025e088c24f803f0d5a13d41d682ff01ee0d941a744638996150c51d41fd8bf606d451d402f814629042be85730106055c23184c301be088c17b866b11c228d401f83a9005e01440fe44638a060bdc2cf866b146a0aec3cd8222886f290445b846286cb0d9421b47a18c062b7c2ea479f8a2e17ea0edc04303b51e760b382490a291e4e51d85430f25128e1be84a28f37039c07785568147028c51d85428f2f27ac4ee451585c223f4083c8330a29028e051857d020e20d417041e3924a078a353ca3d051e29f4145430f947607f453781fe83c720b43534131946a00fc2208100820f28ec0da851c817b06ec28e40bb85ea09d205bc03f0759028e05185e30bbe15b42be85730b06142428181e30a6217ec0ab8a39017602dc52140bb8bf602ec51d84bd03fe154c0168223085a109c26040bb946e240451e88cb11a2110c05d8433025e04c4265879b051502ee2608a39147e041c21382230c6e28ec05d802d0f2e07fa05dca3b0f2e07da05bca3f016e1afc14185fb02ae0c3c05d891d0f2502ee51f89dd0d7e27ac14181ff017a02ec13c40b78eda28f41838295016e09e23cdc0af089d1e5e34b88310f1320cc1fb46378f7e1eec07c803f1469043607b810d14a512f61858a3c881b23f425e440b807e088a1dbc08102a628f20f1c1811475028e31b85310c6e140c284840b081a178c51f85db0bbe15f42c18a390e4a078c51f8a390146027c1db41e38a4a290c4d687890f2e28e451e81e302fe28ea0f1c5e3147e28f44e389cf0eea1c942be85730b0617ec0b58259093e0a2c147828314fa16ac51b86b903c62404465479788260a0c51d879702fe28f23cbca3b147217ec0ff81f702d600b411180ef085a109c1d48a530c26085c2f6479394760a0c28b875703fe130c01680df04451e46029878b861607da31bc78b013e28d447283ea876f28d431b83b68f1f247450689dc8f1b00b40ff478b8afa160c1c2878a8bef05ac2fb478b881610341d982bb01de088c3c4ca3d02ae054c51d478789a616aa3c2ca0d13b91b6e6ba8d931b2a158c6b086208bf3172c2e144e98db613a2047c1db011e17e2356c5310d591e0e41488e5119d1e0613a809104f11dfe19f83b28e0f04a40958a5282ef055c0bb85fa8cd3178c2e0465b84d20c9438e8bcc87530ea455b83b08c53241c465432b849a0892156c2ad0e0d09c6138832a864309c4190460f8c1e196a1a9c27106a510ee307843a8a6f0ab431443198dd214da023c2ad0dd2011c18c8d7e86631ba4198433d8dd20cf231fc6e90c7d0c5e1568316854b0ab415241b1808e0ab40d842a1855a0a82197c2ad0dd2011c1974623808e0ab43748622868b011c15686e9068a368a2aec047055a15722a3c2ad008e151a19dc2ad008e0cea196c2ad008e0cb2192c2ad008e0c92134c2ad008e09a2319c00b0c65197e138866888af09c422b451384e2144a308c6110cbd1976308865c8693183c1a4434b8c1e37ec1a5477d8c22389a3bdc6111c511d8e0c185fa8ec328fc18283bc836f06cc0db821e8ebf0614147475b8a3a2a7c290475988d233123abc543030207da1eecd8907ba362a3aaca470a9606f422d4753996e0adc65c435d86ba22aa371c3d5007e0ec20efca3f05be077a09ecbe30dc62f8209dc13d027613023a8c91d0d4217c23a7c66f0c5a08823a6ca3f03720c0c169474b9cb2396c24b8e411c891d1e3fc82248c6328e431887c50bad1d06728871f1ca51cfe51f830501a616e239ec047055a315419d43d187a20f4c529473b91fa235a322c82f11ba233207eca3501fa29d4080462f8c8a18bc1364735948e14c40d2851c84fb026414c827c8e6728ec1818731830a07fa120c76d147a0904397c30307751cb663386ff0ec228e2395c3fb0c4a104439347258f76027c51a462d948627a43f9849e80170ab4316872b18a61ca4392800a8e570c5c00547298dfe30fa308ca471c4211d471142ad980a05ac60342718c22291a023c04704e2184c156404794720ab402382708e4f3adc1544725854a0a82391c5410a451c862a084c28e3f26944d182248e3b2f8c0968be0832316dc0c885b08e37150c29142cf947e06e418482ce8e330d641994715807600ca388c0f3086a088a386c5c50b311b9e51f83030dcd1c2e05782868437319c10d8c688e1331cc139cc550a5509be6388c730dfe30fc295426984de09a4139470798aa0c5c51d8c7518ee1bfc62e8c3f05491c166b48d7c8e07319c3ae8c688e0339444d28e52806303fc01880fa8dff319c1068c688dfb1a4c11044c7898e2ad426546fb916a1a4445346f99c66391211dc23b047a087a173c0ab01990b6e17382db14a504fe5f18be1027e051411146f7863e088237ac1bb14711bce6e88de48ddf37946fa46e99a460d1c69246e783720b2a370c5410a410d6e1ad83328333) (ReplayFast.packedGroup 6 0x43e3a580210032044408780888e9700cc0de8a3a8e3337b42c98d61191a15fc63e8ba5064a0a9430a8709190e32543a98cab1982335c18d83311ad2007c2b885811d1a35f438c83d707ba1c0c6f68dc51b3e164c6b08c8d18fa2e9419282ad1912326465782a50c2a1c246438c950aca336c2b3833d1ada18cc3a98639058618fc6558cc119ae0c6c1988d691b06190422286530c1e184474f8e2d1c6e1bbc3be843b1be237846e68db91b4e1b6c18c861d0c3211ac62a852a8e3335843a98c8d18fa0a945d283250c2a1c246438c951956330466b831b066235a46be8dc51b3e0ab46448c99195e159466d8567067a35b43198639058618fc6c18641088a194c30786111d3e364c6d38db91b9a37846f8843b0efa38e437746f1868e17d22c4c69307d112fe51e828d05160c1425f80bd0b111bbe5218e2d1c66392c333865f07f61c9c20886250e96144a345c9011195196e32d8a3c8417082c4ff465b8ad215fc010801908c609dc29382f68c5b1bbc1a443e59b120f946c543e19b160f846c4460d9b122aec6c545898b560a0c1464517947606e428b426f8a6e315462e826f147515f651b89070b61144648388e111ad04b609686f11469143e6558cc087972e941e58503946a2ee432d449b8a260d0e3bd8342890b1dec1a48df51bca37446de850b1b510b9e1b882e688c70a5c24d43b787a20eda223ca3500860bb407c443d915202bc1d7c0cd053228f21bdc4c301c6132a0e1c3ed06720dec38c4155838600341c1803902a90b4e51f83f706510b2e1698a83059507f6480859283f7089c25a4157941a13520aac21f095a00ca083c107119503be1d78ab10759012e284850303f500f601e804b01f1029606780d1043d00be52185730afa178c306802f139e1212017c5810b0615cc2be856d0bc600bc05280ef087a18340ab8155147e0bdc335824903fa05ac0408083127a0d1c231862d110e1d3c1fb85b5015e0a1c14186bf147214c4363850f0a21055651f824903fa05541fb8446831315dc2c4415795ee06241248a3f03fa1e140ab83f70d16118a2c4c58904451d5e33588d08d6b1dec71b460d8b0615f451d8153147917fe51c81a903b5145e2a581f6887b23f42c943b78a4a1304383843d089611620c4c9e9076d03be2c085830ae615f42f18a3f005e15b405280ef04921dd428a41578c1a07f41fb40f79562107a077ca43031203bc07b85fa81df28fc51a808101de17fc141815713d20bdc335841f04b20a3a0abc5170d6a055c51f8a3501de17fc141808103121d5a0abc15704451d5e51d85430f1a1d5a3a2c54309851ad651d808109ca180450689dc8c03150c2654517947e28d44e785170312020407785ff148628ec141891d0a861d5c26581ff09ca029c2fbc02d0445145e0c485170bf5046608c8a81023517c60da86b4888705ac2e640a5814a273c2f1857d0ae612142214511870a1472242c447123a290a223ca3b0102020c51f85430996130c05380e30446111c35f82830f1a154a223c15b1471110e22181b51475110e2be85830f3d0be605785b482bf23f445041559062203430240a5805e15b42c08155146a02941a3815e814b055401785e30ada15f42b985830b020be42218a3f146a03bc04082a7138e1afc2fe8283148627a40b585f50e8a029420f8259051d110e0ad8a3885f3062407b85fa82bf0bdc2cf866b084505560af88fd02a90946418862882bf15f42c184470b0215b401784630886057c040844304920be401785e3147e15b42b985830b02094452182a70fe60fdc11086bf05060a1c05785b5110e0bda0afca3902be290c30187fb05ee19ac1c286c688c729042118a770839111e07b85fb036a28ea0aac4430afa160c1a38447147a05540a98a3a888f164c1a388d10cd6232c41a8443088e110c1a382a6888f28e40d480430a6215dc11185890bee180a0aac155054e28e2221c02f0ada160422189e91485110e52084471482027c20f443782fe0a1a1dbca410882027c20f435f947e1ae424242f9849207f2128ca410882108a0b0c16102b2094451f40a59482110c5588601014a1072153c7a1148507f60ac8514805f09242f18a3f005e1dd428a402f8b0615f401781fd036a28ea0fec0f70bf506260da8a3a8147290c4f4891d0f4100be01780a31482178c2be857305ee19ac47088dd06be28d45208a4313d2062415381571482290c4f48189147e1afc041822303fa0be43d0891d0f250d7e0ad8a38854f0e143cd41fd870a0aea0c4ca3f0d7e290c0b58083135a17c448e81570f2503be3dd815b147100be05180ef138a290c15380a301de160c2b9857d03fa290c01780ef0bc628fc4e785830ae615f40fe8a43123a020c35f81570f2500be51c8531005e039c52081891266290a0c4c8dd11c228d43358081002e247417f834f06be055c111803f094606242a18a3a805f028c52088dd148603bc48e85830afa07f40408385005d0a9e499843683fb28ec0a98a3c81df028c52082a7070a15f42c180ef03fa28ea153c3b705ed028605082a683b728e429881da876f28e40d488e1146a010c298867286cb1c7c001822283fb02040a98a3c81ef0edc51d40ef8afa160c07785fb036a28ea077c0f70f3a028c2f185730b0628345208a3f02b6055c52189e913ba1dd41fb86b91482191452189831302)))) (q (q (ReplayFast.packedGroup 6 0x1d1e2a883a48e5f28ec18181b9074d1cb667282f119c50a861508c5518b91bde33786f68e4f173457b849e8dcb1b943758224817309d405c82768e3308a423987628dc30d5419943a58b8a0e922c7ca4906d2163a15ec46f0dc1033605282bc80f3088c231809d00eb01d403c806d019900ae015804903f11c4662085a5147231c463986ff18a614aa35ec2270d791c262c38de08de327a452146ad948627a435086ad01461c4c3a346e99202232a211ccb7056632e2210ca41084229ec21145b38b66099a31ac635194632ba32ec2df046a0b5a308ca3f03721cba307c60f0c210d2e1a5861086630d2c32e431b86360cc218bc31718e90a861508c768c231dec308443b8ef638e21a0c43b1bba37ca19ec33d0dd20d046b946df867a35ba362c33d1ad910ee21d877c869337dc1a442f58b9628f2178c2f114720bd43e38a348d7f28d409380a502011ab63a88a428d1319f436945f98b8a17e2342ca3d0b961d7a338c7c90dbe16b20a4c149148d19a63b5867d0b69199e3428a3e8cb729244f4891d13a515661c1867088ef17142ac42bd801a0af20e1c47703850cae43484f910e20caa165c2cb147d17c623985f08c9f1d6c523463b8d7e28fa30fc76b0d1a19d42da4615814228bc34442ff868e0bfa2dbc72d18d1169629b86148b37238446845898cd2291a08fca370156047a218c4311479161650685c68af727bc2e1456988e21556239821e8a731db42e0452d93d22922294c37706650e6650683988a4f37d41a444d38b96171a25fc6930741121602e803288a328d401c8100887b0ff451a4431860a0db2200c101150603e21fec8e111a10ebe06c80db043d0c9e307865c855b0f841f28a52804f15fc2b4865b004e28e454582f70a5228f2013c0270bc6291a041c0830b0e2902137c8e111a1074651b811f14e21142036c06d00e209e209cca3501320c4a087cde101d71df46f8843a804f33347168ba500b6196c3a980210032043c2bf8c7d191a18cc6cf85711d3e37b42c08e8d0ad2398451d82ad1912326431d82c302720c9c5e6826904de321c64a8cb10aca336c2b3833d0a7228f465184630d8a32ac039806d1b8a33046ec80eb04f2335c2c988d103a20c6c6b08c3f066235b40138d69148236bc6c188e10c822ee428584450e7a36a432986191b7a183c30e8dd10cba0c646f2853d1bea0d243bd8e370dde1df421d8df11bc237346dc8da70db618346c94327947615c42bf82e78042006451e846301561b12171c99d1ca50876633848d18d1082e633821d18d104e651d85710afe01f4037810d8d8a28f203cc07900fe09e203ac07500fa09e207ac021003228f4182808881e3319c63487030b3503ae010801908c603340558584804f39842bf85690a4e043c01380f117722edc1f683ef119615c40758bb9176e232c41a85930a4e19ac2b4857f00fe10c41fe827902720bac07a83b10756291c2ef810c81d7149c35788350042006451e84630a5204cc06680eb015e16dc2d7828314760a3c030817f043e19c452341d99112223424f41d383b20892078cbb7177201f407882788267008400f80190265043e2d282e3147d009e02d8083004e36c420088e1021e007c51a80210a4e074c14c8a3c83a70b9c51e410f8b263584646857f18fa2e9402d8325055a322464c8caf054a18543848c87192a159466d87531956330466b8327067a35b431986390c3e18fc18d83311ad2360c3208083004e36c4200848f1b8a232c2938d9f0ae23a7c6f685811d1a15a451b8bcd0e7a186430e83190a7a36646d4864f0ca6183c418810f148e0fa421e85e3015e1a4c03e8a3f051a1ae413c82830f0d04ce23182e6822302bc1d7410f9ac2211441c8d750db6362c3108da70c4e36fc6dd8dd11b9a37946f08df51be20d2421d877b0efa184471c86ee8107376421a8dda80b7008400f8be317c204fc0998a35027a28da013cdc50b2635841528ba50ea632346cf857f18fa37b419282ad0c2a1c246448c871932325465785651956336c660856719ae0cf418d8d6d066235a424283ed07de164c6b088cb106a196c0b58ded0b023a342b885690afe15ec38c8d7510662114418860d148e178c51f80271b8a367c6468c7d174a0c941568c89193232bc15286150e12321c64a856519b6159c19e8d6d0c661d4c31c82c30c7e32ac6608cd706360cc46b48d830c821114329860f0c22149c335802100323a7c5218e2d1c6e1bbc3be843b1be237846e68db91b4e364c29e83190c3a186439e8bcd00b62f340108019015e022451e830b1475016e4508969147a016c2318529015626b426984be80b722a4450843510f225bc3788418804f291c3068dc51b3e35846468c7d174a0c941568c89193232bc15286150e12321c64a856519b6159c19e8d6d0c661d4c31c82c30c7e32ac6608cd706360cc46b48d830c821114329860f0c22149c335816b0496007c00c8e9f1d1a39042a08a431c5a38dc3778e490efa199c21d865f1be20fec6f087271b9a10446dc86251b4e144c6c98e590a7a39447298741063226844d1861d0c321cf45e78bcd004e092404182210ab61a4c35688a90e2207c443c88c10832231c29683470aaa2804497820b093d009e51f8a470a4e05ac10f805b021e291c33581d3004e00e42ad8a35073e1ab447087bb0332106435c84350b11) (q (ReplayFast.packedGroup 6 0x1b6a0e5c1cb093d15162a28a468c7b28d45dc87b28b43365c32843e79c5a194c1938a431ad2142c6be86270fce20dc6e88d891b1616846f283e70a4e112439545638ac635820edca3905da076a313ce2d0fce374432b83270c790cde07586211bc2189c32142a9866e0aa2435c8a715d62292157c2af0f7d0d266f0834890d31b7c6c042459bc60d22045c24501151fbe0d487ee90cf23f44654865848a0b62431c8331062202a430c2690a55217e6cb87e690b7371431545958b52027c13c414797c6051c5f043078b76165217dc2fb060d1e4e47e879290b3374c6f24827848a0ae23f1c8b511510f7e3ad83df104d0ae651e830b06e90abe65b8cb905720aba377ce5103a6394a31ecdb90ddd0336009801501990556008800f02a90cf631e833c85870b0c19e463f8c7a18fa1fdc2c30c7d0cde1fd83368ca31f8c32848578fc636fa3f3c7e31b790c5e18b87e685430a843f3456799ba159a3f2cc730fc90ede29783b68ec708a43b1480190022922275c47509d51dde11787768ce319c451b47d780fe1f5a1b2c3651479126e6e8849a8e77237439d42f3946e1c1c1798a5290ab024c04546e597c62f84372813e90a337946e28dd08ddf37946e686ee90070c9c6f288028ab3125c4058e591d1a1562427c28700e20a3a30dccc10c3518b66e9862c904f209c231482d9b8a37322f9c3870d4217cc112480b87ee11923fec46b0c2d1fe605783e882e305c43fe45f390161fe42f947118e221f923f4cd950fd104d65f1813517c118765f18be1105a04fa18cc61d06311b9600286e48c47143431148258876392230ec5910c391f3e6c48d8b0b421f3a36dcc41147228ec62a86ff104918363f4860d0db50e8e18183a290971c1c07e4849947a0bf4183484399b6159a420ce510f3a394a0bec75102f920ee63887e490730f3c3bf476382b61d8a377c5271bc21ad407586ee906f364c3f4482d849a1b92415c8dd05ed209e1ec875a904b14ac235482391ba23323b0ca3f01a61d82410caa30511207e13b8a8b04f120762358c96903702bc086459188d61862208c59108211f063e08626903335ac6be48178c321efa408cdcd101f364c3f48db89013001428648079b9a043a18dccd7063520162358c971955200e293872b8cc21ad47248e590ab3144c39545478a8e0c62224ce510d6e394a068c05901a21562179c3010239099e179844904cd169e06982df0b4d19a634986688c47188c1eb8626900316f42cac59d0b291ffe31086268ffb05b41c38691089d046608c8a368fef02ac11146cd9b121b346c5479192161e42340c0af114112961c3868109491fd651f82270e991fce48785d08fe30a5414847ef82b61c62336c7f30cd91fb62e585c50b8d0ace65b82b3197117ee0ad85fa8fd7092c1124033806a00ca3e8c6230c4d1f3e43482248c4b1894208473d9202166a138cd9f0fa209c2377c7d10ddd1cb63e78ba50e79189e6cf8626808f1f3c5d2872d008d19466cf8650888b367c22241b1974a06c2311cba50f9e188a2aecba50ab9151e5d287cf0a8d0cb65d2832c84d32e94134446b8f9e11aa319c7cf0c65002e3e7800b1916327a1fdc7d107f510463e884108fd3367c6d347e78f9e32223f2c7cf190d1f8e6cf8da8868b242c026c64910a500ce0268032865f1f3c6cf8ba5065e189c3e983448e571f4422b872a8fc311a465046b78f3a092c38f417d947a05f451e829709e61adc14547df807e03e23eec9e9013e29023edc79d09890cee3e78ba50aba11ac394833a855f0abc529461b8c360c6a3ecc9070f2514e652489eb0a711f5e07987d5816a088a3e9c60d1ae91f4674f82f51d410ade658856485670adc15982228f9f31f41178c7e8eb328f46518caf0eb108be1178a3c8093012411147cd85e216aa020c04107aa03ba24dcde509351f1e35a8e488f8720c441982208f8318843dfc61d06311ee66468469192a143a3d9cba5146e2f3c38e832c8a07118c1484325974a0c942814365992e32ac1b247b18d8a360224dc52709351ebe3b4876b04411eb652385e30f590c961928269027a2f3a3d6c1ad0a3714c428d47ab8e0e051c2d647a983721af227ccd8909f2362a3d3c31b1982335a195cd890656362a3d2c66b05ed1e8e05882228f430a0c2be43a3947e0b741d1431b8e5a0c6a18cc72d0631159e39685668c7b1cb431e42c38e5a0b0a197c72d065d188e3968622868b1cb41a2479f89e2171a326ca3f0bc61d92034ca4708de1472032c06500d20a1a20bc185099d0d0e483841684e335a46c1850b0c8236a43268dbd0ca637441938de50cc2149c1a182708f3b1394273822288eb11d4523479b8a6613ea3b2ca3f0e9a2a0c37345d998ce1d9463445a19b1221c46c5436588d233020e9c4e706c906660cc81d30bb1099e2d082668f27237441488d4834722d40d188a688cb27a43c742bd948e0af454c8464818f031c51d47918df61b5a3c6c7b30f7a2952363c66b11ba1b1a3c4c15d02b214523c3c00504490d9627283648f0b0264082477d87a2155a099c3f70f1d03d604c8132819302ac07a40c7947a160406480c7148e15e41f68a41018a000452189e90ef61df451f86d88efb0b843c4878e8ef706143a2475b85360a5452946f7830e1bda3a8ca3d052e05f4353474f8ede1dc4110474b946a0b7c51a81250271) (ReplayFast.packedGroup 6 0xc1e18d83019ad2142c6c187e70c82374432886591005055e0ab8a4885e703a406582b085d3170437842b594a61d6c175827885630614264429f8f76181a11cc29f07a1084648387c311950746521837513fa1c5c39341cf86160e9a0d1c7c305c1049e4808592824306f443e40c1811a02cc187407b856a0ac4111406b946e1c1c529830103a100261be859f001100ce25385228013073c20380c100f628dc02f80090a9628d40d1803305fe0d341fa81210ae215fc1f8806b00ce049a090c54b146e017c01980c1146a099c51b805f0a960fc411c806b00ce0c1c08c812106220c04095837105e60f4426084dd0421068e0e781a30afe15c4564807b146e28d406884070a960ba40358067078e0c8c074841714790c8e51b8a3500be049a174c0c107e2087c1fc818106a2124417f41a380f628dc22681cf001211bc060811100d611bc51a826705d204441cd81a304720c1e2378306824f28dc51e810d08a6049c23142e3947a0c2c2c541cf86fa073a108c21104a50abe13987291075073e2cf81cf0b0e37142f18ccd1bda2b2403d8bcf146e017c004854b146a2ee40688a3d045a0c2c42a87931ac20abc51e846904d214dc150800b194618e41fd830b045a1c741eb8e8d067236bc7308735187e09cc3968c9b0eb20d94421831b0d8a35a4323850b088a189c41b853d0f7e186464685c5099e098c1dc42af8d46154c10f41f59cc2144a0f3c3e5055d073e2cf807b146e073c51a80d1094e08e442a8a3c839f002451e822d0645069e1718e50834728d41cf8525109501ee03d873d146901d604c8074828b1a4c450407b88de0df40a28267075a00242a58a3d045a0c3417e880107a21484168839f098207d40f385d10b8a0b64060811100ce0434231814300f5011e1858bcd06060c3448085871b8a37b42c9859b1ac22ee43628647088a09a41398ccd0506398429082d10a4a06ec0f381470b56319c62a833b0f6a0d94646831b1ad2142c02381a2828b28f41d6830b0bc63714141837d07ae00242a58e610e6a30fc48085931ac233345e682690a6e0a841398c9b0eb2210c362873d1772232c6518a3d087a18ec5218ded1d1a0d1c1288833107e21343d7857d0b5a069c64687b9015e067418d87c30d7235a438781cf03ae16ac28584d11c5a161c6518a3d08d209a429b82a1001618e41fd827319361d6442186c50c8e194432983271486189c3f388371ba214f46f287bf0a4e186435a872d17c21bac0a284490cc6197c15486250a2639647248e410b8a17cc350810d0bea0a743a48560875b0eb4237451b834a146a1d6c37d0759174651e854b01d2032c20b43d5869a0fd21d6c9010b2623443358a3d045a0d1c2a586ad00060f5401f83ad148614cc2e884770e8e162c40a80af115222d42e946ad947a152c35680e90196105a356ca3d045a118c26745d38e3e143a2e8ca43000628f4116834702e21a84287844f015e162e51e85c50af30614143450f948621d41c387130b99105e2e2841689a336bc20a84070b8a0ee2267ca3d0b8a1d7a251c7b50f5e17f2248c0e90196133a21ec22d147910e664a850f06350a16298828484cf14bc13343cd8f961742139c5a504e61f920d1c8370c4d0026004846e81cb178c069887a814702bc031c815114100ce06580e50799002621e803300c6002451b84bd147a08b4051829901560db2051c54b147a23f446580a301d211dc4318a428147002451b84bd0872028c51e85c506fa002451b80cf097a28f4116849d04460d8c001803f11fa234433583ad0a6612441be8a0d0d5a068c45a84d1022112463a380bf022110f62cf8a34887328f4116849d0b890dd64d68520814728dc02f83710446047401f88fd06ce0ff433580fc80c7237417b4033801228dc25e803300c6290a019c37d0b0615cc2a58a3d05ce127423b8747030a00bc07480bf06ea088c10f81bd0066029447e843c80c711943ba87730a2900262a5837d0012160403180090b020df42a586d080c7102400485790b16101c060854b147a028c23b818501d21cf448088d10cd60bfc1a683f507e2019c0358063021a124423182830f9a00c2204c1bb08b504462a5875510fa116a004c37d068e152c00485730ada160c51e81111486218c374411188ee1d1c07488150e7a07f44808a3511a219ac52189e902222b8c0dd80bd0a660e4434b89cf139a1db4153849f0df60a0414c81d28223240451e81850b0615cc0888299021a0d3c1474111948627a448085830ae604244e789cd02220a9a1c8ca3d030a0a3c43f83a6869f02bc34189cd1141044637d81d2821328f4341849d0446015c01f83a70a12128a051ca43068e028c4c08983123a27a433383910eea1dcc084838b1212041a084c9811306234447d8909081e1e342e9400986fa0d1c2a587550d9e116c29081b5037628f4333822d148627a400488811485002623b87470b8a1c3407481130212205405f8415043e0bfc39e8901069e28d446884390126236446f84091342267452a83c300120d7437d88a1116e04440e94409947a08b415384f7139e1a0c24e4111827604421c8c6670bfa0ca44ee87bd0f96102447d83909103218c374487f80ae118a43ec1b5043d174e4d485d290f706e4184865c90e31db43da85fc90df170c57d85c090db1edc2fe47b39982159a395c619064a))) (q (ReplayFast.packedGroup 6 0x176c2ef843d02e221cc43a8211147a290c004870f1242127c29985c50aae07ac08641719202234446c80090d8e04440b88047024e19ac37181e3015e176c2ef88df033208420f5c3d307bd07864468889054d066651e843d14861c3c49088130b8a119c0868a1108c613640028557075214cc3cd86130bde06640f0840e83c7113c48088d110ea21cc1088a4312420a9c4b58969114104460938d610e7a2ee419285370542002c004890111a21b1c61f8273193618d402385e3199a0fec33586e3087a37b42c38dc51c5a290c2a58e41022219a43498c8d192a32c42b288430d8a28f465183a50b8a06143dc881506ae0c6c454846310ee123c35384cf0da60a0c3ba81911d1a112473083008223011c2f1812700122404468866b0dc6232c21e8a430a9628f41d284770b8a061440a835708c61a9c267810d050602bc31d81910b6222a435b818d10e621d415381eb08d9011e39e8bb9064a14dc150800b0012240446886c7187e09cc64d8635024e358421e83d71486152c1338375022228f4651875908d218fc0f1815902ce19a434984bf10161ee44398875091e3a344008567008e05542ea881312de22820f1ca430222078c490821083c7002448088d10d8e044446c81710422152c521840906ea1c3c27d89851302260c0cc878d12c625a41e641118a96102409380091202234433586e3087a28f40f183a50b8a0b641ab835908c60434033811084fb28443f941e3947a0e942e2881506ae118c267834f0219074e23e8110823b290c52489e9147a28dc185805f11ba055c0c287fb0a9607e440a835906ae078c1fb822106ce17e412381190c02048405780ab0406182c0e980b308860dc438c811c84e328f411784d70c7606f414184888427170c31d82830d0907e651e8a490ef618243f685c30eea19ba0c5c35b071a22aa0aac58b12d225ac340414f91fa0e820a6ca430e26261c27d411d814a04720a5c30b0b2d050e38084a50e8105065f186ed17c104ee2998520826f0f4426083b280130df4004407588c601d411140cb8f7617f201bca4313561c3c49383c08013002452480cb006e1dd439b851482271f0c288410988c6050c3ad40cb806e1ce40dd8ae30012292408480cb1485042623a82e881f7061430040cb9492152c4f485c30b82182417a866f147a02fc06582470d2e0e4411480e98242087c02e83a6806f00dc2cf8a348187084c11140bb81d20c8a049c30b06e500de004803702ae290a01bca3d001229240c28037146e0c2c068809308ea030c17e8a43015a27a426b87ed050d024e47e854b001228f401b82f3149228dc0688a4313d20cec465834d01f62924468866b14860ff42a58a3701a227a419d839f01261dcc3ba810681270c2c2e184990d0a157c04980ba81f714740da8121014a02b442a836107e60f5417f40bb84b21a8a01bc0091492290c4f4803708ea17043b98775042100de0048a49148627a451e854b05e600dc3b688710a0e17e43418227072100de2a58a3d05e62404468866b0e7a061409b8093045602ec18685c9051e01942318057006e07e205dca3d026e08ac1238793001229242a5890114860bcc4f488d10cd6237c46c8185068e04ec26381090012292439e854b1202290c51e813b026e08ac0c28849098e024c123801311962344335834d05e627a446f88d9068e14cc297839f0a4a044c0a780bb0282052c16f80fa8297290c4808a490cce17941e185eb133a13f415384f70cde06340be4141848e292452189e90b861dcc10840bb8a661e4c6b0800914921cf45dc83250a6e0a84005854b1202290c39a8c3f04e6326c31a8c8d192a32c42b2863f147a328c3dc85670d8a061426381370456024c73089e91c5a234446f88d91bda39042c38dc51d160d1c3678ccd0cce0c6c0a083c3133a394c153844304e227246d785fd082a02ea084c5210c9e199c0a583c3134e267415384431392042424c827c8297292452189e90b861dcc10840fb895a03ea0a0c2471492171c3c4866e827728f409b82470012292452189e90fda249c10841378a96002451e8a491202232c1a68a430e6a0bcc4f481210222147409b85250276052c0a6830d0282055402e856e82ab04842a5833b072104ee292839f0a6604dc2a582f30012292452189e91202234446f88d911961cf40c2834703161dec2638815027608cc02e81550cce17942f5835105fe21e423388a907861a4c4ce839a82770e7c29981370012292452189e91202234433588df11b21cf40c283470a960cec35188490886044c271899d027603f416486670bca0f0c2f5835d06a221e417f439b8cde0a9a09dc13b02861e720c5ca431492234433585bf0fda17e449283f7046606340c586a302d6175c17887990f2a17943d585eb01f20d4404f82fe869b292452189e9017e18242e187730eea1f0a17ec0c30aa90a7e40a8ccd191a18cc23485871b8a3a2c17a84b31ca2398439a8c3f19460a9431c82a107f632646578cc510861b1432384450ca60c9c330865f055218942898e591c921ad42938de51ba21f9c6cb8d831ad2242c18d88a10f7209cc1348325179a2ee4365829e85030bf43f841138a5e1494260834d0eb6044c14085cc869b138c26f8a528677292411784d70b8602fc304432381961312188ca490eda15ea107c20f14a50c3e07588111bc1) (q (ReplayFast.packedGroup 6 0x108404e833f0062088a148c271022228f414885e3041228e42d18019005e28ec25e8280852328ec1488573159202bc055822301e6037c217849311fa0e82148c4bd0ae6160c1428088851b10cc26042858ae62b2407980df085e124c506840c809f013c12381068503013c123851484e307840888209147216042b685730b06178c51f8a3704a218a417b88330cd60fdc31d82831476127401882010142027c10cc6d306be28d2100c0f70836039c10082228063082451c85e3147e20cc1fb863b05060bdc3358a3d0ae60064017804f048e025c1af87c30d7228d424c831f0062061c032404f9476048410f804f074d080600c80730111078610081e0840f00fc23142018bc628fc138878907ed07862cf82091472178c31d8a3f03c228d42c08219040202540458a3c840328d4088821f01a228ea0f0ca370f921f2c17b888d13ba07640f08201040e0e2a138c80d1062181444483be843315cc2c1802f05ce28ea088c2091472178c1388339043218ec00b80110002082451c85810ada160c2f18a3f0bb6177c564876d0eea0fdc35c8a3d0c8a16ac1c082f10f761c94199878104f228d4133844102220ec406f803f00f1086610482710b0215cc2c185e315920a0406eca43147e0a0c51c833900020e0417b83330cd6237446c888f03b20784299820109ea0ecc06e81e913ba0864103878d0bfa1ae417c80888503223417b427184120ce42c0856d0ae6160c2f18271088219da138ca3b14720ce40008a3504e20d7c140841b0cd60bda140c0a10b6a0964057810c84e307a451f4267852e0a641ef83db07c6088a10dc54b06fa1cd2109c36b01990826104883505c108265648a3b0a861cd20fcc9eb0f1d07ae00b80150cd6108406f852883d31dd43b9851483cb28ec0d2854b00ad078e2a1873483af0bb4231807502c612520e9c8d110f222aa0a5ca3b0a96017c0a541b7836e121207bca4101ee107203bca4100fe03dc03b41d18a6e28ec62a8c5d055d01de03f8077083906462f185c2831b1dac2da418b946e2f3c38e855c82e311bc3a240c398ce31a451d821b0185055651e821f09ae060c1474151949228342e740578412015c240414f947e0b7c113873e826f323451e8ca308d2205a094c815098500261be8008823329244f48118823b20a439d41198cde1702046c0b3011a080a054c7bb0bf9011e0c28a3c8013002447082f6806f17042e3822f0d09002651a80a9146e03445218047149227a451e81850616002423a847308e21fb426b8129043d00265218047149227a451e8157030a28d40548a3701a200242a58119006e23f408e88fd0b25047637188e311a100de09b8a49148626ac01b8645023904de09b829505320a6c14b846306c60dec1ab85570b920ac43eb83b6826f290c52489e9147a0c2c34285c70b86075c3ba851482530dac14340a9946a290c0238a4913d2002451e81850252049c48086e911a219ac371813708ea141423984710b821fb41d58557045e00e41e7821f08c60434353828f015e02a41418363032216c4126818d070e053c1fb4137946a049c004804714922404468866b0dc635846f68129148627a451e8157030a39041eb8e2d0a9604dc0a88047148629244f48157026e049c6b08a3d08d22ee419285370542002c6518639001228d448088d10d8e30fc1398c9b0eb218fc33586e31bda04a40c28e410b0e37147458155102a0d5c2598463021a1a9c14780af179a0a0c16088a903223334458848f0892210c30e81e282ab011c5218a4913d2055c2a5878903f1054626582b105ea1fb42fc881506ae0c441ae88a1124a1dd4231848f015e1ae414f82c10521053e0f488a8826f28f42a582270232004402e82708253290c0238a4913d2240409484750b821dcc3ba81068253049c5218047149227a451e8009146a2404468866b0dc6055c2a586d10eaa0b4408c81b502520d5c1ac8463043e084c1238773020d04a62a5878903f10466524822f09ae170c1ac860880d711143294047808e167c51a404783d6211c0238a37147a0c2c068805f001201ac564847b08fa129c13380a5015a164c46884530232074c33581290256113409b406b947a011c51b830b045a05c400481d10b262344335806b10e621d4409814f015e162a0a7c8a102aa25bc153406b8bb6177c51b8a3d061608b402f814f015e04640e9844b026e054414a828100d604340bf80a50ae2062a0e8c047146e28f4185822d00be152c0e880af0232074c225844d051a0bac0948295000e0a040f2845a83a3011c5e782690a6e0a841428c3f04e6326c3ac8a3d08d2002c6518639146e03946668843067a07ac5218171092e1c742c38dc507ae38b42a5814f1bda164c46883fd1ac2123c4398bb90d8a07443968647191a1ee422286190636194c3df8d69064e14f428588370fce36e46e88dcd1bca378429380eb0d6a38cc3318e4b0d4a20cc730855885b3176c13341d3947a08b42de81d2851b130429041eb91fa232a0f1ce2d11ba1b1c6b08c3f0d8a1cb41b28e61060d074e14d828c8333004c00b81d282e3011c51b854b08de28f411683a5061617140c282b906ae0d640908390822316a404f844106d21092023c46f1202234408880470d2612fc4398875102622844b78969054d011e02387370421011e48088d1008e044409381e3015e) (ReplayFast.packedGroup 6 0x48423041d9849a120a0e9c5cb0bf22be42e7418783fe02743d14153947a0c0c21b413190de2922095ca0d1155044651f86b90945040651e85cb030a019203fc4cd152a1322039c07f00e60a2207bc303050616aa06ecddb010609fa03cca3709d2089434885ae80830b740208078819b069451c40b98a6203ba05bca3d045a2122051c07f00e60a4a04ec1ff005a07da04dc9071195025e2d58ae5065102562818a3c812319bc524408b948e1534238821e811327a42e04087948e06d423e82d080ef025404540759ba6196419386610cbe0aa431285131cb2392435a8527105a379a036c22705ba09ea027c9ad148500c629d853f0e0d00be1048a390bc628fc0178a3704a218a441983f70c760a0c2c185731476127441482f70cd620d40368a3d0bb6177c564804f0bc628fc0178a37041228e4128862910660fdc31d8a3b0506241c51e85730b062b2403a80310ef6272c051858a809f290439e8a35009e150c0c284cf06f6099c03b82230a1202da03bca3b0a8606141d3847706f607fc05a85f680eb00c448e8a4280db082451c85e3147e28f42c1829900da1db431d8a3b0506133a036c5e30ada15cc2c18a3b147a0a6451f810d00da0bc40f48697099d01462c38db0805f00bc51d404f88ca290a025c3350dc100be2f18a3f009e290456485730b0600bc17b8877147a014452184650ef60b8c40a87f8805f178c51f80511486160c01785b5015e0b8a017cac9041228e42f18a3f009e29042c185730b3e28d4017856d09420bdc33584bd00ee000435c84990f1227a41c080010cde08844ee845d030e283451e849d0e8a0d5405f804b00e901463ba87730a2900be01785730b060b9a017c04f1482167c51a80d10b02160c017821f10aa28f2025c03f00a60aec1d48051009501de0008a3f0eda1ed40b089ef0916088433e82cd00ee1c5c5214077815e0dbc086404f8b0215b402780d1088201dc017809f011201dc017804f0882034401889cb0b0215b45648087048e087c1bb83390666106c40a88fd03a5021e0188087012201dc02784410062273c1048a390ada160c2f18a3f0e7205842fe82f10f02157c01f8285044502463378a428113109419c821f048e022203bc077011300c452187890cdd01de027809b0062273c25e858300ee0bdc44785b5015e162a03bc5810ada15cc2c180f700ee01cc086404f85ee15cc2c1804f05ce00ba027c031146a19ac04483390bc6082451c89cf009e28fc34e821f00b2073c51e4089810e15b42c08031139e167c25e8583083602842da80af0b15021e2f18209147200c44e78a3f01521ce43378a42809f28fc4e780a90e72091c3378a42806b23f41ff4031812e013c51b85e3147e160c2b68209147200c40b58a430e2e021c38785810ae6176c2ef8ac9011209dc05c8a3d05320a5c133802f006a167c20982f7050619ac100841b06720a0201ac29705320a6c51a8035019a022c220842506ee0274199882b01be081c1d44089947a00c40b5809f146a013c51b8088809f178c51f85830ada082451c803102d6290c38b80870e1e16042b98ac9147a28ec0a980810eea18ec2fe8743009e028404f83790d8216d2027c087147628f404087750d2e0bdc483804f111e16d4057858a809f28ec24e82f70cd628f4100841b0672013a043c2f10e4a09d2040c7c30c5100c651d85430bc628fc0438a37041228e4128862910660fdc31d8a3b0506160c01880a10e4a122c11085b5015e162a018c081041228e42b685830bc628fc01882f10f6a09d2018c5e3147e021c51b820914720944314883307ee18ec51d828305ee19ac41a85810ada15cc2c18ac90bfa02f429981d90836127419c80310401021e0438a350b06024404f80dd1476039e51e830b0d09037606e8299147903762c18087146a024410989cd1386082451c85810ada15cc2f185db0bbe2b240178a3d052a0a5c14d8267006a027406e863a819b28d419c833f014a088c1b88130813b0ddc51a8441014a087c228803902560dc4260833f076902460438a35088215b40408a43041228e42c085730b06178c51f8ac90122125404f809713ba27a420d8077067200bc51d80d1043e1e2447e8247019a02bc4508815102620343a286b90ded025e2f18a3f0eea1dcc3e1886681231db43cb4035946a110420d83390069021e2f18a3f041228e42d180870eea1452043c5e3147e082451c87bb0b0215b42c1859f08260a0c04885e3041228e42cf80810b0215b42b98583005e0bdc3358a43010e025c04080891479025e07b841b04ee0ce40738a3d147e1eec20982830b460a042314091813a01dc07b807306d9022604b80a10bc628fc1048a390f76104c14182f714762b242cf85a30b0215cc2c1809100a601643518515067216d40f580af011102462f18a3f041228e405481bb1476073a043ca3f0f76104c1418a3b13d6277404382610d09021e3358283147e02a40dd8a3b147a12741008053039d00d6045841f0836087c0738223006a1afa040c5730b0609c4040808701221a9a040c27103c204442c0856d052228d404f829f0882106c0738a3506e2110404f85810ae6160c51e808110aa029410f8101006a088c1738a3a810315cc2c1802f010201fc353429f852228d404f81e10b0215b407b429183c204442c0856d05220bbc1708831083e))))) (q (q (q (ReplayFast.packedGroup 6 0x28e2095c8130255033600480cc826b016c09a85750a190e7e05a8494863b152418e439b8c861c221cbc283060618ea1c8ca3b060608fc0dc835c86af0d5c52442a79b62190c1534195832a214a1c6c1bb074d0e2e7288e53134613941648a3907131bfc51d43798c1a20da1bbc5a904ef09dc017846f0b310dce41b87e90fa618821b5ca3b00be154418b403b807617ba1b3c20901110d9623e85fa86c3027c25a435f8a960024043836914810d7651d8a3d0a860cd2096cbe317c2016c096832a853b0a7451e435b88ea180a17fca3b00be145a08fca37023e02ac17f42bd948e0df415e435788de086213ec9b50f9609f21aac22d05c50d460d082d4824b04943c2434f8eb2210a1a6ca3d08de0cd213bc4ef15920ee210dca4704ee2b2410d433b815e0fa20ecc1d901b90cd651d8477074a038c038415f9026057a199c6410c8e1f4c6c04329864a14aa191ca470a62147218fc8fd0f050c5e51d81850f150c5662e883a862315140364279813e09e42ca879e860f00f401f83a882a324740a842fd995e3312177ca49047e0862164c5d905f900a62b48029074d0b1e33588d085630ac4523427784ee291a15fc4f10fba106a158c37d0f5909de2a5837d04ed0a3621f85b2851316b42d780af040d022e16482c7011628ec523854305a109ce41883f680e328f40c2809d099e162c03882ee8193032451e4195832a21720fbca3b00be28ec0c0855103ed09c649088fd1026051435587c30689086652485c504e1067e0bf819e841b08343ae8a388117022c523846e820337642158dda811728f45238a3b05920b1c15f82190202022c01483a68433292410c8a3708ea173c3b987750101086652380db01b215a210aca490ee60542102ca490d3507c602d87031012030a09bc21514a503c61cb82ba80eb19e4369406f85060c0c25c406d84021bd422d405d83721a7451f4057906a18a2012c025148500ee57185ec804b37b40128a3b045a28fc1178d610b82173c0a8853913d20bd46d8803b07ae015c1ac84710ef5015e6668469194631541408c8d193232bc66288430d8a002c31c83fb0c8e111451d8543045a3a2c1158229045e135c09080e9039e01741418bcd090218ec1348a390db61c447308057040a0d9409b80dd063635ac29e850b106e3714313403b9ac233342348a3f045a328c62a8281004a14e46468c99195e331442186c5001618e41fd8a3b045e05440c285430b8227a46d8890111a219ac72085cf05ea278c2788ded045208ac1bb8e8b154635d41288d811cc21904222806f09ae04840e78bcd04d207443dc831b007635846b4850b0fce35f45e682691cc228ec2a18ccd147e01d440a8d611ad2142c3f38d7d05ea0a0c3e48289091202bc03088a91b8a01b40f88e2d07ce0f0c04181a706560ac203ac63b14721b6c39a8137095638b43108e510fd201d201dc4c5007618ec1418291013a02cc06e8dc507cd00ee6668ca3179a09a40e887b9063635842348c550502323464c8caf198a210c3628d690a1635f4005863907f636043208445147628e436d8531007604dc14685770c4219fc3f480831b8a189a037c543148211c419c860903c6031451c841b0142027c10c4025947608a41158377045a3a2c5518a3f045e11d448e892715f239042fc81e30a860614265877b14720dec40a863b05060a240578dc5120222a40128359017e0314037869d0376141c2fe87bd05ee02040f8830680df35d46b08ccd08d23154140800b1476078c51c8ca30c720fec31d8283187e06142a18e6109120a4404e8117016603745e6822304d201cc139852b19361d6442186c51b021904180842101e211ac1b2831b1ad2142c3288d611bda0bdc24783e6804b2be4117822b08ea24742fc8901015e28ec2a1818506f6132c26b81210466073c2448291013a19bc0308029004a02cc36985af044601bc18080fd0d520bda183c6d3038e21dc30a827f0bce23d2180c66b05ed082623a8486839f28ec0de8059039d06be1048a38809306bc1c18714807302cc024401181ae00e400842ff80fa0a2217ec7030fd6030a17cca3b0a9e061401542f38906000c06e42ef830e05ec11141db947206940ed41d5949219bc4f585c0839707540e541c98a620ddc0e4428b815e0a2a175c68511410ba610983dc82bb05740ac8514821b01bc086428790420a1a15dca0d044a2b9c2e742b1906e01d66dc8074855f03ac153c85b1bc50a7e51f823b0ec9053e51f814f153e1d8214dca4707121d5214cca4704ee002451c4295948e11cc22d4293936a0a4a0e9c5c503a50a4e4888404852328ec2a18730851b07740128480850b19d434685b48393069438d41ab88d228f2036c1c9035616ba01ac0af00690106036804085030c5c63382a1054a310461f8aa118d109fe5208a35088223ba022ca35008a0c520e9c1d3149103a60748a3a836f21cc2874011802206da0a1c1431481032e0658a3e83c7078c52341cf839e28ea02bc057147506660cc8a46815302a451f427b90da28fa13bc51b148d09d64328a4884e32924214858c812f025c51f426193b6292203bc3ef00ed086e10d8a4681bb03746ec42258b0a292200ec01d0032030a109c023003e030a104c0430ce5081e14182868403291c22d8a990a4107fe52385c108ea117a0f5c91d0b0907a6215828c83c3) (ReplayFast.packedGroup 6 0x9fc01d88f3032e01120bfca3d0b8a05fc1bb40458a6a01120b2c1f9149201642f181610d4a28f42e28165147a27f438b87b5086d059611081f9149201642f186a502c20594088418f8e2e1ed402786c903361a840c785ae82ff0fb451e822d06d21a8c0bf825d051d016602c87690ed61f0c17042e98e060ba202cc7b503f2292420781b9037617f2024c0590091117e09f84e1028d0b363da809b106220cc3d7869702220b340578286831728dc38e8bcf0316071217fc2ff0f7d114e3578bb888a33944729870109ce1b921d3c061074d10e625382d0805301940144437845a10da11cc23906c50d5638185d90871069e0d3835514a9113e6ba8869087911366b58d7d06f1112e2b187d0853b32e414e8cb68047008c01084f882df05b40b787ce82eb05cc0ba87ce8037006400d84f88887291c524876d0a0d10fe52485c30d360bd41bd443d90be158c17544398f0e030a21bc67d059a0dbc40d442f84261b92192ca39187e1c0c192442986e636e2103cc5d040d109611f82d68803328c2008a3c88431da421042d78606022c16b44218ed61f0c46541f98eda07e220ecdb110bd106e41b83cc880f21a420344179bb210cc6ed44158e061432175cd6905d504de6ec8ddb03b210cc2158136880320742004413903a1ff21e8c07304450efe29e8372832732541e8418f8326063c2f642eb877e0baa208ca470ad2078a177cd690a4e0efc177440f948e11bc28f40698a8601a21ecc3d90efd0d4e2088e6106a5103605180f4881328f4231868485d30dfc3df8d610ffe0ba41974387947a0c2c2bc433b870e0cea18cca3d194611a418c4233846638ca203c3d710bd10162348438880332ac1fac4690f4d0a9e646824281d70a9c075410d8ffe22fc1954093812628f203ec07d02190ede02d80c2873735a41db412d865216443df8d750ffe04b419741699ad614f20b3c16702d21452153c39b054d0fce2dd859d04ed0f7e23a82d10a86291a1ddc69914910e0651f83bb153e16e21afca3d0fee02520dfc1bf14750d6651c81a50a621a521aace511342394a1a2c69d14750c96430859085ff0b242c842ef9bca3744175c85f079e1f4c6be42b186fe1efa091c463012a02bc17540cf946e02b402f8371019e048a016ca3b03721ccc016872e853306ec18b40cb8eea032a13ac9690fb509c619287e518aa0ca2127c4e70465090e3fe87a7063611a41ea423381d60bcc6f0421f946e2f3409e855c840f20ec3948268838b1644394837e838711c41ac8720812f1a443f1404d94762474524804d07be02bc04b41b794760f7c026891d015e292451e822d05c505665238543010d04ee51d830905fd025e1aa8a3c809b25c44b78a37009a0514355404d946e25c4490896d009a28dc09d8a47123a06dc200891f12420f7c23a8add012e20bc465404d920e013204bca49147e2b74523837d012e14241f98a41147a070c1fa81211475025e523837d1492177c2ed823302b228fc05783230a3a28e429286b91476002452081c3147a171412181850516162c10386830b56025c3bb87bd0f761de43ad84ff049e09fc46841b7946e0f7c56e896d12e2291c51b891d1492248402681b706fa087a0dbc96d124225c451b804d148e100409d8a3f123a11d40e281b6843f005c0098a4703c228ea0e2ca4706fa08cc5238a49040228e451d835f04ea28f2026c1590f8601320dbc96d148e1004119813b147e2474524896f043e28ec1388a4707020a640e18a40827724744b8896f12da2bdc23a813b12e225bc0a2413b8d5604ec5248a470bc620d436c8a3a8277291c2008a490bc624041a28a3d05de290423388d305a20ac41be81c5147204ec31781b68803150c51d43f986d20dda1fac3ef06ed0fce5238069019a28ea1f8c3ad0eb10f9e52485e305dd0f8e716832686ef1714116837687bf25bc0af43db91fa232a1eacca10b210f4e51e8ca308d20f4665587b284d309a43f28c5510c10e261b2881d071230fa092c633024906261d583ad0c6a1d640c4436786ce29220d8c3b503610f3e6cc87e6879b366442b43cb9b321942199c6df06650efe36f8d8287731b1419943b78d8a360a18dccc306350a061408c9887630a0464d400b8502002a150c2a119310eb61508c9a87570a8400543918e5a185a1bfc72d0c310d963968c96864b0c942d24351864a14da134c2690b490cd619a8a3c80e301c451d40f181e22922183c30714690d3e1c88a3c835306a41b242c386a228fa0f5c1eb149105460a88a488113022452442bf93d20afa008c37f00210aee15d8a4883a3100451a419f8452067a0a2c9010289049631a81248313210c1614125869e0b0a047c1d118820a9415083ab07f618fc3ac8ccd148e310415282a119361c4451c82e5008606b429884ed011e14c41348bcf064a2ee45e680d305ca010c1e5859f148211040928057031107460e88c550501074600583b7191a0eb451e83ab07f618fc66782fd19360ec40e88a46876329241d88a46876f326431a87590c7d0ec61d88a3a876b09a429b41d183a209a45e7876d064a2ee451d8a3d179a1ed411383b1120e23443588a430e2e27ac1b780e70b850ec60dc82df0bc6022c35e43ad999a0eac1fd42fd947a328c23482fc8757328c51e800b08d218e2082c37102090e861408c8d0016326431a403b8076)) (q (ReplayFast.packedGroup 6 0x28d401688e105ed0756418866c827728ec0c2813a839b29244f587c50e2e1d3c0ea822706de1b52001ca3b030a0c0c1138e611c5a290c7208a3503c608847288e530e02110c4d18002805b28ec51e82e1148e20d414282b71b62333c5db83511476315418a83ad03e628d41f58d6107f60b841f88843147e291c0dc8a3d050a0dac1488445039e150c399802d106a39847168ded1c820a1c5238a3f0822073406c823c850f30fc1948287003e210215bca3903c611c41c0423d847a1842142ca43146a0b8441988311946333c5db83511476315418a83ad03e60fac6b083fb1cc238b451e8ded1b62390451b8bcd043e04f41c482b710860ee42228401191a0a9c23482eb1ad20ebc6e287bf059e0a12200ca490e9e17a40ea43438f860b82143cd750f620884143840080ff01fc51d42cf868636e206dc2cf1475012606d804886f3107c17542cf947e291c0dc854d059d0d0e51a83790686109a1f5c8e507d50e66524891d07310ebe62a8a3b146a28dc09e83ae854f0a9c37f8436884b292421285ce88931124420816f0ea61f020ecc1d90de509865248a0d123a27a4130436f8cf202bc1b7836c884b2be42e142859b9a08ce212825d064e149c3e3866504660a1203dc02300f50f4600d83d08147028c65544439ca22104254884e80a3043c02882ae887f0974293443d88f20862157c643055d0976416825c884b371411b41a185ba0684212443b81161ea220ac7411ca90f6e3df8173000a0f6a09cc8a90272119a1d7cbb7179a087c0e242cf947e0ebc167407b803601ec15643b785ea04ba121c7750b9d05ce6468a3d194611a41db405b976e10dc02d8c8d176e30fc1388c951472090c20a817306a90f6e61f8bb7146a0c941ed4415991a2edc61f8271192a28e451a8437082a090a1dbc3b70f7d048e0918a3c886f323461f80c103561e9a022c01b0089108e6468bcf04d23254655829d0f4d01e6089877500f1010641c82270081093615081f2819332345db8a350ffe03240ba824d0846188a213cd610a79032664687ff0046006c27c82b301910cbe5db8a35146e2f3421340c980b60cba00fca3d060a089c00f802101922a541af421f976e087c51a44339aea210c3d8843d053a1e9a210c4210c8510b62268db885f728f411382fa80f319ec3694003800601e2213c13d065d108618c87fe883f0d0c6b04381947e0b7411383050fde0ebc1c042339cb2125c119440b9aea112c197440784ca199424b8e4087b714341bf43b19b620882184c3b10eb10ae60d482a8850f3714109870307ba0bcc14342219aea371411041f7861207da143c85f050d08866b4844f1afa08dc11083271b72198441b81b7003605bc15481d905710a1e3298286850b06dc142413985ea1c2a07ec0fd0272102a1e8c7ff0c850b5606982d4862b0c541384239854608e21dbc591076e07121d5c03b148e28f451f823f0c9907a66ec81e91bb50e4652385e3148e0da60dc840e86cb06142e2847706f61f521a7c427085a294a13fc62b04fd08ce7208e591cb6394472987011c8a139c1194287864e0a1a1a0cdc504410a1614282a8807700ec52143158e520c52107c18f055104de09b8003041d01fe134872900fd0b3648586fd08a90a1e37982868573126c0d442639c66098a0ddc1b9037617f2148cd750c96158c1dc420f9bb2376c06e84330856083a110c2371b9a0c9c11082878cc2149c0db87c705523964142c513035109fe6f0834084eb10ec33142658d6a198a131c6b51c9509766e98de6846f374432b42219ba2379a0ffc6330c7107ce1d586348017002c31a41e18c6618d20dbce8b0cbd06c6745845683533a2c312419b9d1a197a0cbce8d08ad063e7468624814302842da417f826210fa0b2c2f504e9047e08f8a3c82c30784523406980d2291a065c0cb147d04be1438a3c8183028c1c840bd846e06a2008c7710509003600680108167101c22740a384e20d92031c063099501fe0d8883a80ef111432a406385ea018c03f407388be137409f403b807623f42c9403b8076291a038ca3d030a209a01dc03b0a8601c403b8a490eda27ac51e8205088606142fc830b01f610fc03a8a3d00e603d203bc0771479013e027851c80ef00ec2a1846f0b8a06141bd847700e201dc01d854308de0e94038822d0b8a061415c86a702420314131827680ef01d4116830b0b8a061405180f480eb04bc060822280e328dc01d854300ee28dc480846f00e201d4465407794921db44f586e9070a28f4102850703fe074c03a81850c0228e421f8397052202740598223109e0b140124071947a28e451b81850b8a01c452080770bc60b3203bc40f146e28e40dc8071148206142e282cc80e300ec2a1846f030a17141bd8477147228dc480844100ee1cdc0dd834f081e232c21082cd0f860e5c369807105220274050856b0afe02cc1e8841e80ef28e43da854300ee06f40da83f880ef103c2f185ab045a0a0c1a6403b83f200ec51c8a4908de01d447e88ca80eb20d40f14059855a0994366403b80761da43b581a2808b05bc0ec403b87b628f40b281f91492016401d8ac914821ed451e869701a201dc0bf403b83f22924564883503c620c43da86970a8606dc2f181610e2e23f451b827d0bfa141c08880bd074e0a4430f80750d260bdc02785af031e07cc4fb89fb091a) (q (ReplayFast.packedGroup 6 0x51a03aca49047e0d5a01bc169021a079421f8038801b0eac5248a3d0606291c0dc803b001a1dbc3b887c3006e0ef2006c00d1482291c0dc8a3d0756290c03a803b011a053c51b408d8d120a1a03aca47075600ec3b283df045e0eea01cc327047100de069809b146d00462c38858801b28f41278a37148e06e41d58a4900760034172823d0dd220d420881e301ae090434d400d87562924523800d0d361dbc3b88514801b0eac524824f146e03c451e8a43001a00dc52381b9060600ec6678c3f051635847168a39030a150c16885e10bba03ec1bd8073002208bc147884f030d00465248a37006e2f341da8269075a1d644218d75060606241dc8ca31bda0eec1c989270dd220cc3e181cd0d1200445dc8db101460fd41138185060639044278dc50dde01d201bc1d30ede1dc43e186e8801b0a2c2208a4314721c5c1278a3712020eac52489eb147a06141818a470a8606e401d837d001a0a9c2f085dd007211d423885690a0a171c01b87ed047608f441c884f023e03bc1d9803f01da0d1c111835b016a02c4151816504a6080c16d8815078a1164215813880730eac52480390ede1dc428a4039948e00ec0dc80f1147a0034153844114720eac5248a4313d606141818543049e28dc1dd81910bf205fc1c989270c12070c07d86e9079208ec41987c30406023442781cd0d2602841118039007e0742028c051043d0a9e523854305a211c414f428b849e07f451b423d81aa08f2143ca4913d61624493821081832f3461f8861064a03020a2c169034d03c61278a3707562924506881302ba05140784285906a232a03dc2ab00f503065e68a370b2210bc060424f948e28f401d814e82df29244f5839880eb1ec4059870503b2093c193801b02de01d411c424f83ca093a014ca3d148e000c0c284bb0051093e193880f087e08e63e38265047109366ba886902f107c64078175804605d40f882fe848b09d411cc23303620ae210fc8250cca06dc15481a903ea38b437c400b8502002a0f3c41b07c2079a0fbc3dd061d07ce20983f507aa0c6a0f8c02300360aca0f3c41b03ce04f20e2c6f304ba161c0fb418d8cf206320dac7a705dd02565db8c55046e28d404a81f1082505e66ba81c5039e05b62b18704827b35d440c816c823f28f41b1817904720a3a086c1690851020e2c381b480ff35d46d78a41069209146ec8083021a18aa016cd750859000e5db8351146a3904001802d146e2f3409e807f075a28f43ac85c5148e11bc126802f0bc633346f68843031228ec62a85430ef611dc10f80e30e7a24046d8811f148607cc0b983331b8a164c6b082eb02d20764214825d1b9a149c1a58e2d04871f1c332819b0552063c11981f51ca61c0412786f8823f000c5238243049a00b451b8a350bc628fc3db8a3b0a8628f41bb822d07de0fb43458251024220cc1a687af023d09361218003148e28f451d840f02b206f41fc420f8466065c10742439482167c51a416d8836158c0d341438286158c0b641f79b62203a08ac22d0b8a100c1f7811483cb37140f241b3947606cc0fb423786a20c5451d420794760ed410341f59cb607d20d8ce590361065e72c8196846739640fa419b9cc2066a0dbce61036d08767308320840b168411b41e5879608da0ecc445046d073e2d08652838b0f2c32941b5879619520d3c373079905b61b98dba828720dc6dd412585e20b7c2fe411f850611fa002c0051475045621e8a488217090c52440c1838a28ea04ac07f18aa15741c48095147502b64218125052102563fe8729018100b65238003147600b451e81cf061628f451d846f07f208b40da835c80eb076429340418dde05b40a1402d9482167c51a400394920814521802d146a28f42348075146e07f4480873d1b622edc1a88c8d05420bf41268d610c7e04f45e6807f192a0f4c1dc844519460ebc655861b05d635a40568425140a282c51d8c5511a2236c4738ded1c82291c7308345021600b41028a431bda28d403a8a49146e07f4480873d148236c45db8351191a0a8417e824d1ac218fc09e8bcd00fe32541e983b9088a28ec6518cab147a11a41d7861b015a10945238e6103a6315410f81850eae1ba441a8e410dfe078c2988e2d09d6000c51d8835146e21340f288390082118c012828b0f421a12001c095199a1cbc0308002812b35d46b48db105d60c641df8db9012a0f44119410b947230fc10e83970a8e0e9c1df86711b72069c1a08e2c815b29243b987750a2901d6521802d147a28d45238a3b039e0614185854300ea00b452487730eea145203ac1d30d3a04bc18b80ad022a045c0858569061606142a1811f06f601d407d427b976e30fc1948ca3191a0f6a0f6c34f0831001651e822706060614002401f9aea007a04acd751b6236e41d882330892190a002c005012a102405781ec840b28ec5218a49040a28d401687b70eda27ac52385c10a8611d449283850a0e078c28e8a390a661c5c13d8a490eda27ac2e089250e721ae420086d5147a109451b80af030a0c2c1db427b8bfa18c416081cd147908165238a35005a29243b68205070a09ec524802d148e0e143b682050db228ea13dca4704f628ec2a1806c844320d437440db947628fc0dc854305a211c406d401f85d2102a00cc019003d07ce6468a3b176e0d4462a8315192a2f3410f82a6805b) (ReplayFast.packedGroup 6 0x5163b98775034504fe0dc80ff146e31a4633820d0dfe28e43b385d90b6e0f0c3c840ff85be0b52046c5c508de031c025827708c6097c3ef408585be10ec3b240818bc60da2031ca3b148e178c1b4406183720b5c3a64033815e28f42e2812e806328f42e28750802f1af451e4013947a11a46518c8d076a0a8417e8192801f021448380170bc217746f680311b6200346468a3d08d2328c0ff82df0066027c25781fb1c5a003c00980ff199e053c5e683b505420bf4421833d027e0bdc2c98d6107721a4c03085af0d5e2ee4031808501022922031ce410ad2060c3f78c3f04e21b743d382eb0736018c3df803702d21c040f282f3064e0602031cc3f14760dfc2a1808d00c5018651e80610e5d04fe124851481ff02140458907149209243c4851505ee09443ba86d3059a109435882f502aa150c51d4085802e17842ee8031001a0b7c019809f147a12bc0e08a490462092451b80d3029e1c640c1801911fa0c0417085150b2620d43ba81d3096e1a9c17d833f09620d3c12d84188103241c12488cb106220cc1664037828a00da027c85f079e1f4c0b64017947a070416f804f147a005c007808b053e28ea027c6bd147500c60068033013e0b7c51e81fb038229240278a3701a6053c2d3859f0bba00c4524823109aa00d417a8153147500c647e84410f12075407f83f70062074c0aa404f809e28f452481c10342241c4f4803311960bdc41a88890e3202142a18a3a809f0924019821105ee21e4447890714921a4c36989c9114d00ce0e08a49001a08c46468a411b5e013c6678ded006635d40408475123a39040bb8a3d194611a40a78763146e2f3461f8e2d033e241c1da82691ac20a843ac86dd0866210c05687a70f6206ac382870108a2020c1ee859b064e203c5dc80110b0e0dfc29387bf066e087a058c75901590206019800d009e37b46678a41191a06bc5e6819f076a358415080810a6230fc71682690eb202b40b58e4101620a7438081aa8163003411881c10026003c0b5856902ee39040198d751482013c0d78a37033e35846678c8d179a0ed415080810a6230fc3ac88430f6202b471689071bda36bc37283dd027e217c38280830162203c193838b0022149c3e38665036e0aa40d481f50df2166c5dc8587065a108408741ab9aea210c3d88daf1482328c36e84330f4e1c14041858700722144293416b947a070452080810e3205ac3cd89690a0104fe48384370b362ee2040c04f035e28dc00780130ad2020441a864f0a8628ea040c907119500ce52480810066013c09f81ab03fa28da0d7c14f147906ae0a78a3c827f3584298852f0a4a04fc5248a4113d207aa09fc1b3038202041be82950bc200341188013001e15a40bb8e41191a30fc15282a11c5a023c520804f1bda333c6d78a37179a1d6442183b9147a060c6e285870e7a01ac5dc8327030210dc09f81470b7e0dea0c0cdc5001a323415282a1179a1d644218a3705d61bcc2938239043e0e2c228810f065a373418c810c81cf0c640b440818a9628ea027c0e7009e29040458a490492167c4838081147a1dd40e981550a8628ea0aaca3d0306070438c8013001e15a400b82df05a2156c1bd85dd0bc20b04292815504b2042418940e7946e013c5208a49049228ec07387750a29039e069800f149207042cf874b04620b7c0c085f10a86004c2b4817713d2170c17a80e706f6096407884b6809f0984520403386fa07041048a4113d2068400780130066171c17a8a3d009e0df452089e9006607aa027c5690e461c640c1804f099617742f0816b010a0bec27d83c1068e138c3be40338382003c00985e3006502160b58085009e127a0d0ca390a6206ba01dc03b0221064e1348192833f20a4411418d844e18420b7c1ab0f65057e13886dd100a3234194803b18a5029e053839e8077003401d8a3e8267290c001815d026504460888a41146a238447e88d08223000c0888a49057624745214111947a057c5238a3b159204440cf8a4703c60e0c1fc415f8222291c51d818d0222291c51d815f03420b740b782350e9a28f20d0c003147e07e4521415f82be28f20c6c1cd147e0b743fa8a3c82df04440d08a3c82bf291c1168356822304440af8a470006178c15d8a49123a290a0afc00303a22924506818d147604445238a4302de08bc51e87f50606095c0af80af06d907460888a3b148e0da20c6ca470222000c0c685e3149207e4521418d839a04445238a3b06d1044651f800303da28e40e88a3d147606142e28a3f146a20c441987af02220e5c0c680af025d07b652481f91485074647e88ca839b000c52481f9148502867168a431aea113c37985270e0a203c6e6810f04c6101c0cd80a1055106460068a3f007628ea059c0b30fa6217a0c4c00d147e00ec51d41879aea3584382844f023f1bcc2938e41030e1f1c7288407023d05fe1408ca31ac20c2436e80ad086601dc379817e830f390437985270f8e19940cd82a9031e08cc0fa8e530e021be427381f682ff0c9c29386610f8e047e0cd811e82cb08741a982a8823f08cc0c782a881e3238c17b407f80fe0d22077c2430f8e3944203820e81db20641eb880e80ff01fc6ed40b5948e149429d8520816336bc42f8a410106203c01c85870c5900360068a3a81470cfc0f640a1831e08cc0fa84971c821be2046c13f09b6)))) (q (q (ReplayFast.packedGroup 6 0x2904405877b102a08b400b88fd030a0bdc0288a37000221cc09c4001946e088452189e90a8600040e58014802f00bc51a836902ce05742078a3f07ee0172000ca3b08de00bc0008545040228e41888071147e290c22e80150fb228da00ac02f08de28dc11685c5002a02f451b401582c2031c2cc890b08de17140178071147e290c00b877b102a025c07d81d513d204cc1638079040228e400a803305060c3403780f705a6024c4e7862f0c9209b438f86ba8067061423785c506f6242c11684cf0066014c12f825500790006032822d148627a42e28071147e11bc0178a3b0a8605240c2806d14721174033830d063a1274267884f121a01540b080c70096088c116846f005e1714063859904aa01c451f8a37000204cc16382f900c20232033ca37017a2f341da803b191a0a840388ccd05fa00bc2378149187e09a40568d610a86021c23081bd07f236bc65186dd086635d400987b108d21e9c38280830a3214bc2e28185016e02d41168a4313d238b451b8a3f02c20004063804b07e60ab440780110662241c04981330a22051c5dc8dc5065a05cc00b8dcd0ffe39043bd807f00ea1f1c37c8815080e07d40ca8097082a0592032c7d9146d0156116830d0b1602bc0c285c5109e133c51b806500ce01541ff859900060d9412a803f00f20be408140bd848e241c0834033830a08b42e2846f099e00cc23183ff007e1dec05f83a8812700bc23780b5045a28fc483883310620fdc09982d9058e28ec2a1846102c201b41a280c7009601bc09284cf02120232038ca3b005e06e4207405386f6118c1474051805e28f40288a3d061608b401a858a80a301c451e830b01ca00bc47e822d0a8606142e2846f0ea20e1c267817106f60dc41af80af102a014c01f88a105322734054805104be09543d280f880a309dc063805080e306142378071147202f40e44051830a150c049812105a10096065803b045a2924117815103a60614185812f015602bc6e28543191a11a465181ff084a000c7208227199a08ac47e8025179e0ed415082fd10860cf46f6859305ee0b843c48d610cd620d406883b90822135c2b48c3f038618241bd82691aea205405f80c50dba22a415f87a7091e170417587050cde07642da86b1038e2ee431e832b02e6203c0e28e2d0ffe3734293833100a100961168a49044e049c01240cb845a29241138a371202164c01240a3838603a204ac52f05190136026814c80eb29046d7858704fd01860658112802f1a940ae880a8017009452440059476291c47e88cb000a005c0058835105229046348c67042e082c00e8475088200ec04f82df147a089c18184b500c217742f0850514a60f642318094800b150c52181b9003a0b442f18a4900b628f418180db105206e416885e10bba00ec00580171486178c02d8a3d08d23154646828105fa328c5248ded071638b46b0808f003a084c06e8dc51b6223f403a8a49002e29040058441013e1bfc51c8c6918ce085c105801d1c82001448e8225059213c40514075906609cc03a40db884a0bd42048609141a054a04ac40904f101d601d8c8d199e03fc4218bcd0772081c03586dd036a00e202dc2271479002e098805b120223440058369146a239c46d8a4300061bfc51c8c6918ce29240f589df091a04641ce400b8262290c0018135147a04c400b8a4100ea007410980dd00b6240451a85931ac200ec6468c5505022edc3ac800b0c7e1bfc61f832914722f3404a816f0772005c6d88a3d08d2328c1d7861b0736013c03b80030262234447388db1bda290c1c58c6918ce277c2468293199e036c13d810d10b2149c1a5809b06d104d60f58368826300ec6468c5505022edc11b87590016016c4808a350b26358431f88d111ce236c6f68a430716007410980dd0006005c6d886ff147231a463385e3149207ac4ef848d05260e746678a3d1946210c23486dd07721e9c1cd804f02322f3406d827b021a2164293809b00ee0d2a08cc00312021b2c1ff40db803a084c06e810f007628f42348c55176e08dc6468ca30dba1e9c6b08db10dfe2f3413d810d1b8a373202dcc5514860e2c00e821301ba1bfc0018a35002e36c46338c6914721d9c10685b7146e2f3c09a80db0bc629240f589e313be0e3c4658a43000629245068425007632341408bb70eb2002c61f8329147202540b7833d1bda28d40dc815d07d620c41fb8d61147a328c66783b908d2016c13d839b009e043403b88590a4e0d2c04d82af003e0daa06dc8fd119620cc4188369146e290c0018a49141a10941fb80da813709141318e2c810b20d447e88ca802f005c51a88e105ed005e6338017149202144f48a42810b319c37f8a39002e29240428907013600841aa8a3d044e0bdc46588d911be046204dc6ff18d2319c10680851472176400e80c30496241c51e82270606102436b4085946e02140a78a3c810b021463386ff1472005c63485d9041a0b1404d8c67002e29244f48a42813704c4524408582aa021451e40178136178c16f81b908f611f42568016813704fc0728a370bc606e4045809b0cba20d40f7845a827f08d42f181b90596077c0f780d701aa10e208cc6ff18d2319c1068a390bb204c451b8833027e051434f8119148504c651e81b901fe05142e185c102620bd423a83870ef6205419d4155844e28f20a9c0e301f5) (q (ReplayFast.packedGroup 6 0x5406282fd148e290451e8001199a210c19e82911b62113c084832706ee0fbc51d83ed024206142e280b7045a01c42ef854308de23f46e2831f1196009c07f8d6103d2008a016cbb91c5a37b400880c7002a031417e8843067a0a446d8844f02120c9c5218497148e28f46e284691946315451d8c8d0de6149c132808d0466098c0878dcd005a1efc0c5872b024e358405c80a1187e0ca40ba404d818e005406282fd148e00445208a3d00023334421833d05220ddc1f78a3b07da04840c285c5016e08b403885df11fa37146d88e2d18aa32346f68a35176e021418f88cb046e01a40138d61020e07a412683270045005e001846f0a8601c41bb85c50002020c1f783ed002e33340908843066a010419e830b040e28dc0838127004e03fc6b08031018613e429882eb00b230fc193886101ce029a020ca3d14762f3c5e68387022e0c5a018ca470022290451e837707de28ec1f68121030a171405b822d00e2177c2ed854308de040420b8a530a4a03fa011c0a11b1613e441e817c8023008c52380631476004451e402398aa00c45e68a47147611bc2a180630f260b440d28c3f10c228e40de8d611aea005464680c5040e1d640408ccd10861ec451e8ca3020e01fc3828daf012e008a018c031106a23f4465403181c628e403180ad148e28ec0728ccd0f2635842c38e2d148637b42378543147a08b4008806d1b8a02940498375008236bc421804d00d60c9c0668030808328ec0ac8a4708de28ec2c38c551b8a010452380ad1476034403240419b5e0102032c07900c9038e5238a3b034a14c4034406380c628ec5238009043628e2031ca3f00c501661dc839b00b101de5208daf05d601da022cdc5008902fe407825d0a4d02c66468a3d194611a4081408b999e022c6664045838a01143794031802a32346f6810700620f74050407b80f613e204bcc8d083605d40d3401f8df6007c04b4083874a038c23b404180d6010203cc22d147901de2c3885080e70bac03b40599b8a044a00fc2f50251004656485df0bb6178c00885c5045a01640398a39003e1764381833b05c5007e2f18ccd017e32342cf8bb906a20a845648073187e1d644218c55065202c408c8a35030a171411685df0bb60044185840d003d01ce2a181a50229016640a88130ef5007e6ba87931ac21c143d885871c5a290c2e280bf045a37b464687510632371427c813d023e1ffc126852702860c9c0198dcd04c601e42038e41092e021a008ca3f0f2635842c3859f177228d452185c5017e33346ba8a37179a015c17b88df0022078c51d4011947230fc08c801319461ec451d8185016e004424b827d18aa02fc6468351054230fc0588d751ac21c1451c8bcd146e38b42348ded0182079c3df8083064e047c2938265010e04ac6b080bf191a35d43ff801f02820162008c1850a862f343c985c51bda39043008c5506f635846ba80bf00261ec46468351054202c465187051c5a290c2348073065a0dfc07b81e701060c9c00f81430022149c03c8dc51b9904ae0a18032823f371437941198b3e2ee461f8271199a02fc6468106810f38b41318233010d02e605f8a41013e23f42d4822d0bb6177c021881f04ce02e441a88ca822b14c447e80fe8227073c1028587083904266d88dc503b1041e51e8ca30809040e36e8102820b0e8c51f4047808e0a22081c7a70c363334002859081bb28e4176815b0bfd008e6f68dc50b0e1bcc2938ded1b8a161c056808f077209343078a3d01ba0b6451e822d01420f841f2802300361a1c23184ce819b30fc138859f1771029601d8c8d187e0a941508758812700ec6468c3f054a0a8405840418f2637b402085c51479010601d8c8d148e150c16881a5187e0a941508391199a2904081875910860e4451f8a41148e03340d28c3f199a38b4521803b191a161c6e28e411b5e0294194886117722f34470810501260b9c02040a59482161c6d78dc51c82290c7168327014a07cc1c580928207291c2a182d1034a040a082c22d1479040e61f82710b3e2ee2056ca3511fa09ba027c41b009e1c146d880091ae9021e056808703610236056808d036d03fe142851c8193044406440fd81fa28d207dc11104f500a60148a3a81ef00ec0b940ef831a28fa026c04d1485002e113800a81db171426940e98222108a000c46f00020f9a025c04b0429037611680011001036e076802c8197114405a40ad815a0aa2063cc55147600ec1d040c598aa28ec01d8c8d050100360068110817f062408840bd822232345db8351054102d60018497148502b60d48001031d029e000811e8143000405040a58002061a049c00102fd0236000819a810f00040cb407f8002045203cc00101dd01d60958a4880e300041ab406d8002086201ac0351491019e3ee8a4880cb00042c740618c12292202ac7751491014648e8a48809724b4524403d8ee62922000c001148d00ce6e28587100d00be05281048003000451e4017807605ec0538600800300bc00b800100661ba441a81991475005e01780171482000423783f9053628ea019ca37002e2904000837707de031c51d814b061603a200bc00100e2005c51c8a3f001228ea00bc001005e0af200ac1910221000651d82e1005e08b400b87650f12290c2a185c508de20d441488310a321184036808707ee14cc0de806f07f2) (ReplayFast.packedGroup 6 0xce46678c8d029e2f341da82a105fa210c6b0883501aa035c2088c3f04d2041c1cd8dc5044e37b40c28303011e0ee46518db10166042419380071ca2394c38084e709ca0f7417986f30a4e01a40878dcd101e1c146ba88450dc6048a003c001147a28fc523800d05be1fd42ee85e10a4a089c1b081471bda03bc181814f179a11a46468ccf006e00e43df852706fe1bcc5dc810103d204dc070875b000d00165208daf00ee166c00f858700e60cc42938bb900d200e401980090009002e51d8a3d0002004c5208441000628fc16f800d044e0d8404f800b1486291c0078af5106a03bc3fa80d701aa12b42f085690672193c031852500b213c4008842b0569004e0238a4280230004278804100461062005ca470bba00045238a4105be0252004c6ef01961d4c1584003800628ea002c10d023a3582001ca3d000600b400a8514800700040048185148e150c009800305e2049434b81bf0022118c1478a47004a290a001ca47148600940028a4300ce00040018a410882027c0c28a470a86004c204803f002200ac02e80f8800b291c0028001148e0c2c0378697146e06fc1788ae3147214c40218901058e002c01080570b261b0a005c00100de1a5c1858a37148e2b8c51c8531007606fc02181dd12020b1c0ed81d70cfe13c413585f9000201f422386b311a1000e0008009148e150c521804d030a014423a84c3102a328c7208067000603c47168d75002600ec2348c8d1b8a0e142c3811d004a078c6b08a39187e023c1cb82a5025e102442784f3054202bc00e801b05fa0fa432588b50dde002c47e83fc80172ee4138815f00161ecc04587b1020e05e40278705008a0cc4330808d04661f1c6f68526801700ac07e400983a6290a001c001002600ec523800301ba290c1be8a390a6206940308a410882076c0b1835904460264176804303c611c40178a3704121a3c0eb800b1202164a001c185148e000c004801700aa290a00bc397093a08a411580a28013074c521400380020e5c52380091482110404f8543002623f400b8397148e004c00c8001072e291c0048a410882027c0c28543000500662318018802f28dc06780d106e2017c2b4838d024a005c0008a3700be02ac07a88cb023610d442283c7006222aa00bc223007e005a00cc019024e002a00cc68500ce290a00bc0010abe12dc06980a88027291c2a181851486015400081d306f6004c23a844100a22902009c00106f602ec23a8051002e13c4020841901e6037c2624011813a00161cb8358800700ac31b81bb0139000651a800107d63582000c0030002333a001c04b00221c140028001147e02b46d88111191a02f40f083fb1bda009c51b8003147a0bf400c8305044e00d4421836d07720bac14b810909f202fc3074011800a012c0888c8d017a07841fd8ded004e2f3c02d80ad187e004c6d883b905d604241f14005804e28dc52380051aea000451f813b147900160028a3b0006290c05e8049187e1d6442180471b62004438282eb0089001600280ad1b6100160028469147900166518c551bda149c0138a37148e001461f80291475016e0008a3f148e35d42a0837d004e28dc0d6832308e20e0451e404b802230fc0248a3a8023009c00887a70fc203a2024c027146e291c014c001147e0b7402d80490586021406c8410800b02d40028275011a08cc1318e2c800b37b40148005000228fa014cbb7065200443d38027179e28dc0888c8d0b221efc06d80eb019204b2013c0110222323405e81e1016a290c5238003176e28f465182fd08d21ecc19e8c55046e009c0238db11c5a00a451c8c3f065202c4199804b1aea113c0848ded03fa000400583271ac228fc6678705000a17842ee806d06320974293806b01d60cbc3ff8019006a01ec218404b809604445db8c55046e00a461f83290162290c00180471b6232340fe80011ac228fc667810d000a0c62025ca470222323405e81e105fa004451e84690f660cf45db8c55046e00a461f832901620ccc7168a430006011c6d88ca3016a28d46f681fd00020de46b08a3f199e042412e8005064e149c035813b065e03aa014ca471476069451e804b0606021400081050052078a025c001147d009e0008a3d147e28ec5238227070a1b9c03840018006290c013800100ca012c1a14071947a28ec1818a47037200a436c406d991a07c406d400180020e52035c0010135003e000800e806f000401b4039800200e2034c001043d019e000842480cb00040854063800201d2030c00106cd016600081ea80ab00040a8405180020222025c0010095002e000800a809b000432d4035800200d2023c00102ad01060008066807b0004048403180020182016c00100a9009e00080508047000429640178002170200ac001007900460888c8d19461b745db8c55046d00060088a41148e005451e8dc5045a031417e85a91b6238b40638c551476290c6468ded11fa005c0088a41148e005451e88fd1b8a08b423480c505fa328c6d88e2d018e315451d8a43191a37b424b846f0a860ddc2e2800107de0fb4666812110860cf40208207020e0ccc011836b146e049c31488d101fe00c46b0884d0a6201ac1758047064e1bcc2938265010e043c6e6810d0f7e03ec22980c0804700445208a47147a23f40268031000233341168071005a38b46f68011018e))) (q (ReplayFast.packedGroup 2 0x2bd441a82df01de061406b80d51bda10442b48c3f04d2041c0028001147a291c0058003147e290c419800f05be03bc256883501aa035c2b4864f15ea089c18188d10f4a06147208e2d1052027c19c80070046166c43c830700a60bd42fc80ed10d6067401e4007947a000451f8a47001e0b7c00680ef095a) (q (ReplayFast.packedGroup 1 0x232a002ca47000a150c51d40059476000451e800b1c8220a46b0808f0006333c51f800d191a291c0a78bcd076a0a8452182fd10860ee46518e2d146e) (ReplayFast.packedGroup 0 0x291c0008a3d0006053c51b80051202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000004040000400000000000090044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000004040000400000000000090044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000004040000400000000000090044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 100, 103, 154, 174, 182, 207, 210, 215, 219, 234, 250] 0x400040008848000004040000400000000000090044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)

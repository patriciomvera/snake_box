import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x420740c815)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xde1ac33863)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e88c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x120890)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1101d1)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842f821) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c69897)) (.fork (leaf 0xf61d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1ed)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109147) (leaf 0xbe15c0f817)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c658c7)) (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x11318d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de37c6784f)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14620c11803)) (.fork (leaf 0x10d1a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x124818))) (.fork (.fork (leaf 0x104131) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758730c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xc21742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10d1d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021842c821) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcf597242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c634c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x101147) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467851)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c440871)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10f195) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437851) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a895)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x110197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1b21842c855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xe618c29833) (leaf 0x132834))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x10f1ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8a1)) (.fork (leaf 0x2022043e861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0x11718d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x108133) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x103175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbd5732e4)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10c145) (leaf 0x12222408809)) (.fork (leaf 0x1171a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1181c5)) (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45588d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3945a8a5)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122894)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234467891)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1181f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc35863)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3a473867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1151d1)) (.fork (leaf 0xd219c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc658523e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d1ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5602c)) (.fork (leaf 0x1c62cc51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141dd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x18620c21803)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1151c5)) (.fork (leaf 0x1b61742d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394568a5)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0xc21742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2581b) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbbd702de)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6788f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1dd)) (.fork (leaf 0xf61cc3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1c5)) (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc758723e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x114197) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10317b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xced96242)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642a849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1d1)) (.fork (leaf 0x101163) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f63d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da394628a5)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2ec568ab)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x120810)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43685d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ce4ab895315c510b614688d7084f240416343db8cd62b1a1ecc3d907b6103e19382bc87c7122c53683e28817054c0aa82c487cb2b442a080b3047d0f8e40789f113690f7e44b889b05850e661cd839905790a3656a88d3051a235a1eec5270edd0f6e56383d9087e0af4172834887b32b1c21f808f02490f56563843f012a04921c7c391071e0af21e9c36b06e20b121e7cf2d1e790c5e18b8d9a87830c5c6cc43bd862e365a1ddc3171b290ee618b8d9285bb0b7465843b585ba32ba1d9c2dd19590e9616e8caa87430b7465442ef85de328a1cfc2ef19410e761778c9e872f0bbc64e437985de326a17bc2f719090dd617b8c8286d30bdc640436585ee31fa1b1c2f718f90d860058c7486270c4c6114355862630821a9c313183d0d161898c1c85fb0bf4601430b86162fca19ec30b17e10c361868be485e70c345f142e397aa0b8c1798bc686730b8c5e14337958a176219acac10b810c0e561830285d72afc175418b957e062a04ecabf0139026655f809880bf2b0c02f4333928e2db44a5433194ee20bc4ef4321915625dc4a2431f872e0af218dc2cb0c222284302414982922b2218ccdad106236ba18bcd8f0002364218ac1eb1599010656481450082052a187c08f011101361a4804d06a10c265fd8bfd060f186c56740b7816e2b4217bcc79059a31ea177cc97193206ae56681ab15a10b7665282d1194d0b6e6328c6318722c5c61d400b984e002c188831318be0b6c6098c231866002c18982fd18be0b6c6308c47189230e461d8c2f18420c5460842db98a2313c6048b0b1815002e18b8319062630941888c17061e301c1858bf906120b7417782f7060e0b6c0058f3b1e722e22005c00b172d0b6e16d8ba4860f0c1c5d742f785ee2ef2177c2ef17990b7616e8bdc86130c245f54319984e30da18bc31306220bf46258c4d187230ec6138c331846305418acc0317f62c145fe42e385c62ec41648bb285c70b8c5da431398320b3c60d431185fa0c3c60242fd86220c4c17e82f305c62f5c5ec8bd1178a2f1c5e08bb503622eca189c30d17cd0c461858bf4861f0c3c186830917d10c3e1858bf6861b2f7c0018be086172fb41658bee86130b7417e8bda85bb0bbc16e8bca85df0bdc1778bba85ef0c1c17b8bac860f0c1c1848f391e6e2e1a184c00b17290c1e16d8ba285fb0b741798bc885bb0bbc16e8bb885df0bdc1778baa85ef0bdc17e8f371e6a2e1217ec00b17250bde16d8ba085e70b741718bb685bb0bbc16e8ba885df0bbc1798f351e662e0a179c00b17210bbe16d8b9e85c70b745d382e305de3cc47978b7e85df002c5c642e385b62e6a16ec2dd05c63ccc7988b8085c7002c5c742dd973a0b6e5618b9880172afc5c5400980122d2c00542d980122d2400542d780122d1c00542d580122d1400542d380122cfc005400780122ca40054005800a2bcc00342d1800a2bc400342cf800a2bbc0034003800a2bb4003400180022bac00142cd80022ba400142cb80022b9c00142c980022b9400142c7958a2b0456f42c595862afc56e42c395822b1456d42bd957e2b0c56c42bb955e002a159caad00150ab6542800a854f288c00542a1943a002a14eca1900150a6e41f8006852b20f4003428d9072001a145c837000d0a1641a800684cb1fd400542618e02001a12fc6fb000d093e37c800684771bcc00342378dde001a116c6c7000508ae362800284331b0c00142178c96001a108c649000d082e323800683db190c00341e98c82001a0e8c63d000d073e31d8006839b18e400341cb8bea001a0e3c5f1000d07162f68006837f17ac00341bd8bce001a0ddc5e5000d06e62d88002836f16bc00141b58b5a000a0d9c5a9000506c62d38002835f001c2d28004835b001c2d18004834b001c2d08004832b001c2cf80048327001c2ce80048323001c2cd8004831b000c2cc80008313000c2cb80008303000c2c9800082ff000c2c8800082fb000c2c7800082f700242c6800a82f3162400441778b0a00220bac583001105ce2be800882e3154c004416f8a9e00220b3c54d00110596272800882b311dc004415788ea00220a8c4710011050618c8004827f0c5400241378626001209ac30f000904ce1868004825b0c2c002412185ba000208fc2db0001047616c800082330b5c000410b85aa0002084c2d300010416168800082070b3400441018596002207cc2c9001103de163800881e70b1400440ef85860022065c1bf000903260de8004818f06ec00240c583720012061c1b7000903060da8004817f06cc00240bd8362001205dc181000102e60bf8000813705f4000409782f60002048c1770001021e0658004810b03240024083818e0012040c0c5000901fe061800480fb03040024079817e001203bc0bd000901d605d800480e702e40024071810a0002037c083000101b6040800080d701fc000406980fa0002033c0790009015e03b800480a301d4002404d80e60012024c0710009011e0368004808b01ac002404180d2001201bc067000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14420458185b21602094c129158d19163318ac68c87198456346418cca2b1a31fc7b515a518f63d88ad28c77235456a445592f6115231cc1ab158a1b9a31ac00105bd18be05b8ac50c5d18ce46b8ad48c630b340c143c387862b521e3c3c715a90f261e48ad4879b0f3456a43cb87962b52315c2cb0111048e0918ac68c5304945634625824e2b1a095c12b158d00b6164802c83e307c4566431d800a0c720e0c2d10381076e0ed8aca83ab075456541d783ae2b2a0ecc1d91595188e16686cc8487090c5684245848a2b42120c24115a1091e1238ad08c431dbc5674147828e2b220a2c145159109f613e8ad288cb1194569461f8d1a2b2230dc2cb0c09162e3448ac889431a3c564449f8d162b221b4c0090b150d4e24f84a115c10c361b4835318da31bc6328c6305b6186c1a98c6d05b6318c6328c6f0d36314462a8c3f184e0c3230dcac702b6313c62a8c3f184e0c321a9c3530c36187c1a98c27061a310461483450b4e0c2419e82f30b7e0ce45df8af91781187e1a98c3b187e309c186461b987230fc613830c8c1f0aac140451f9c86147c722460b87da11741fb83f30412083457041d383a62b2a304c9590665181e07380e30579180e56387c50c3210da300cacd03460c522f2c4bb09722cd42f245ff959a067c0fc81f48bfb2b2415b8055028917ee00485630b15052e0a58ac88bf312ec59a84b88b7f16fc5e945b18b623c022fbc5b11dfd0d4e1a98c5a86130c245ff45a78b4e30322fac03d00ce0d2a2f9cad1016a0adc11f45f19bfe0dcc70045ef9c86240c72245ed855e118c3438146826f0d2409b834a8bd7001416245e99aea0abc6b945e79a8e348c69545e5908e25122f1c35115ee0d322efc0910629176656885470baf02b411f405d80ba175c56445cf89aa172a2e6cad5070610bc1e641f383e62b322e5c4bb166212ca2e4c433129517162a3823e8b87136c25f42bf95421712157c2af0b860afc56645c38fd22b22157cad3055e2b422e0cad3050e145213ccad3050e09e4113c229044e0af2208c41112062b522d9c2c90b650d86567877716ba1dca188cacf14c20bf636b876e85ef02ec08f82bc829f228444e82c282932b240a48b09029d0bbe1fb83f315c10b764a48b6f1289002e2e085c305ba0bbc1858c9505ee002c61382fd185e0d8416d8c4280170d8416d8311188e31740058c768b8732cc65e45c1999e33021baccb319750c2e1ba85c106a63174185831118911706639835318b2313c6288c7118ca2c64631435386163114613830d85c630aa185c2e305fa30c2171c3530b82170c185830d0b7e0b8a2e1c309180117062d38c0e8b7f16fc5648bcf0bae2f422dfcbcf00ba2f422decd81000e360a2ddcdbb000a36f22dccdc9108e372a2dbc5b7159239cc2318e708b6f39c44c38e72899f2b2c76884cf1da516c677e85891df50d5678e82d91e3d0c4e79280091e4d0c4617e8c350626169c1888c1285fb0d542d8830905f916c62d38c1086132fec5678bfd061211c4563423f847e2b422d7c4750586210c4a245ad959a13542d4845d0b5706840fc81f28b532b340fe804f08b1169e60480b7181507be6fc8e0b1c1a37fc7008df3166e37aa0f5cacd03d602fc0f745a5858e0b3c16245a3908a11ea2d0c87910e60a142e982c68b3f1dd4567459d91060b1a2cdc8a70c1e18122ccc1ab016e08fa2cbcacf14c61dc22cac9b716ce26e22c9c76d159d094e1c08377058909365688247047e02b41628253049a2b822c8c03d07020d2a1c9c0ad05890c7e1c9831e84930924568458f87ce04d41f6458d959613240ea458994de2b3a2c3cac90d1615542c2c695058d160e52f899314a515fe09982c4898b13042628ae08afb132425a457b8cd22b1a0d3c1a7047d017602e8acc8ae3035c06d82bc8adf122424382bc8ad72b5446b8b6711b11556564868b039e1a221e9c3d30695154e4698ad48aa31abc3588ae28a9f27cc4f789ed13e20b1c35486ab15c5153675a89f51d6d01ee001821502ca01ea2a1c4bb166612d229dcad30562119229cc8b5128914b669b82591a7114a605f82c488eb22d423a45279e06152c782451f9222242c16344dd959a116c26e851d963a07c228dcced1a0514664be8950829b0534564451791b62b5228ac27915a5144e56681f5163e1162286c9e316d2279a0f4cac90562053a0e6c1cd03d21a3216acee505aa3b9a283cb2304f1140e56482ab029d140656982a909090fee72183fb1c8913f656482b7029d13b60a78ac889d7387471742d39cfa0b4c73f44e79e0e139a274cad30f69129e2538f1089cf129c78744e593de27b457144e194ea29c457144df959a126c24a81f089af29d43f38ab0897b27845be89e489632b3426d8458894f3c2c16b8f0c89471d643ab82c2890722c4241448b8cc62b1a242cad3043e09da241c8af058507d60fa8acc88f725f44a444798416093c16342519a6e094469c427b84f62b4a216c42d15a90cc6224833084ef09dc5694477915625dc4a7447591660b0a239c2d70aa909fe13f8ad288e3025430e8ad488df2b340d484d50629103e196840e88db1d4c235ca631495119613f8b2704f511761fc83f50589116e50a845983de2b3222ac009142629d4558444d94b229c4528444b90e62da443b44499342268c16144378cce2b1a213c8fd084d)) (q (ReplayFast.packedGroup 6 0x2b2415881448e8b38ac3a1ce3b1c99022e045862a8e8336741748d9e8e7f2b4c1588276890b0aac242473d8d863a4439c8e9d0e773ab475e441188220b1239cc6c90b6e129c340837509ce0ed239bcd171a551cd6306861a8e671a5423c47318be61cbc0d589de8e5f2b442a381a90be51cb60e581c70c811cae31081ed0b3d1ca6444888515c51c9e56386930c2610da392c4c915951c8e2a08ad08e43285425b42e990220ba456a471f92aa2574272459d8b3a1e0c3c3871e8b3b1dfc3c387890f061674571471f910e0b1a38eca1509b621ba38dc80d0cc11c66264803f06911c5e1218b1d04890a9615281f28e2b07e41bb4713959604dc36f81d48e23266425a470f809a11722c5c0b7016a162a36cc45701aa10aa303c6070db11c2e0e8820b0c3d1c1e56386150d2610da382c995132e0b0a381c99505711c06101820908b91bfe10d81828dfb27c44f982c68df7266423e86f994c2292a04ac0950def0c1c56346f5855e0aa431f424995a2091c58682488a3b2b3428e845881bb0ca406e86ce8573202c33042a5854a0ae457046f3816e18b41f546f185ca18d2377c03101ba00b2376c22504460af2375c7e50f7a18fa373c1f903fa1172371c287052618fa370c1a30c611b7e0fc81fd05891b6e07486d988ae10aa36ac2a9050e0a02369cad1033e095412146d1959600f40fe81d68d9f00cc01646cd9336267416146cb92b6110456a46bd92b6256456384c9007e0d2a345ce4d1c9e0fec71b8e211c4d19f674b8eaa87773a3473483ba8cf7391c72b46759c4a38e2338ce251c6919ae7018e168cd3376c6f745bd9bb637d22dcc5bd0b71199e69e8d528c0b34f46ac45a58b4a349a2f4cd131a4d16ee6898d2c87430e8468143b9998a337a1b1c36319b10e5e6628cd8867b0c642f48e0486330c642dd8df086330c6419e83970772369218cc3191bb90cf62f0833d0cfa35aa2f0c5dd0cf635522eec5b10cea34fa2d8c5a50ce234a22d2c5a50cd634522d2c3a10cd234121d0c3a10cce33ba1d0c3630742336a187c2cb00260e3c187436386f20d8c66340898596035c047821d0111119e16f846686ef0e04440888b06ee16922bcc8b10c1a0b2c3aa862d0c0915d64c4881a89c7285c2f044cf954617721e7caa311210b0655086bc832f0b040cb40a185820282032c4e300c9018e2bc8062853315d414c425d8aea09720c7c575031d027e2ba809e85c70b8c345430985c6315418484cf18d50de61718379079e315a16ac2d50b6119fe33f85b08d0f0b5434346c98cfe1a1a363ceb31d851b167598ec08d873ac476046bf9d263a8a35cce931d411ade73083c08d6b390472946b19c7e394a357ce411ca11aae71f8e508d53387471846a79bf6383a352cdfd1c1d1a866fe8e108d3f0ecc6f343179abe0c5a34ccd61062d1a4669a8d4a8d1f342c68f400b801633ea346c00b19f11a2e62a837885c71a2c1718c2c8d1730a462043139e2a0c4a1dacf1306250e7e78a8f1886eb3c4c78c430b8616338a19cc30b19c1002e185800b19c90c3619c8cc886171a2c1ba83b5073e0c341858c928d170ce466646898672332a189cf170625129e78484a68b633be42d846879dee16c22fbcef50bed1a0677985f685ab3b3c16a467f9d9a0b522dfcecb0b7d16de76485be8b4f3b1c2d343c19cde0f021dece6d07790b4e73582d30b6e39da169c2d31d0517a66f685bb863237621d9cdab07650e966d483a4873b369c1ce45b99b460e5a18cc3b90b7216ec6d083191b6116ee2dd8dbe8b7316e46e643179ae20c5a1b2cd6f06c90d166b683448b7b35a419e43b98cfa0ee42de8d670bd235da2dec5bd1b0919f66a8867b9a7619d669286719a2219ae680866999d6199e66b83a186c6330a1bccc6906110d8e267866707420de46458c6706c5199e6598cb4899f314c1e7cc2918790bce5e082f286ab2efc1794313879e0c4c1aa8f2286270c4c79543cf879e133c1aa8f20899f0c4c79442d585aa3b8c2678ed885ab0b5477645bf8b7e3b842678ed68b7f0b5477545a78b4e3b7c2678ed48b4f0b5477443c1878216dc73d43c185a63a1a1dec3bd0b6e39e21dec2d31d090eee1dd85b71ce90eee1698e8087670ecc1dd83191b710eee2dd8dc6876716e46ea43a5874a0ecc18c8db6876716ec6e243a58b72374a1cec39d074a0c646da43a58b76370a1cec5b91ba10e5e1cb839d063236ca1cec5bb1b810e5e2dc8dce862f0c5c1cb85e91afd0e5e2de8d8c86cb0f041b285e91af90d962de8d8a868b0ef41a285e91af50d162de8d88867b0eec19e85e91af10cf62de8d8686730ce41d9830d191e0e7219cccb319710c2618483a5072e0d946464309996632da179c3450b4e0c2419e82f3067216fa332c6e3159d198e76d8a151db915fe4ce86d70ea6188a231ce671cca118c73284411ccd118e4ad8ad485bf261c2318ac8824f00041a8804d0afe0b7a092cac7007e049c09283471602094a0c1c2cd0346060a330c001108620ac4034447887e2b54223889511ad197e16580cf015e02222cdc2cb0b35154616580b30111153e4f689ef0aa2153a26bc00909ad0cbe194832f0641196e3a6831a8cb30fc458483ea8cab2b1c3328b5307b5194e567877716aa1dd20e6c1cd1591033616780cc8c9b1dcc567464b8ee22b3a1e2c3c515a9192600088068c8f) (q (ReplayFast.packedGroup 6 0x1f4c31e81b9113e05ac4a3818705d603da3e9c16b030e03dc4da847105d20f1a30ec1330cb10bb656a843f07990bae46389b482d718c43f88acc814305f44028845128a1ce416f80999592025605a83ec8077159c569803b0e9e2b3a01dc50b0a0a00ec3fc8630807705ac04a8ad50aca159c3e986cb12b22b1c565803f007604fc176403b959e1324563803f030a2b5400b801315a60b1404c8185058a13243328ad514be024401d8811132626d204cc63f0dc61f240338051068e048c408861d05d6028404c47d395aa227c19942ed82821e7a050c0a105d91bde04880c7048d18ce05a8ac88077013401d84af0f3e019c3fd42ad8f8a2b3a0b5cb7902d507b63e286190c8905ae2b280950ace141427d850b102a2b2c56a889f15a602440c28acf0e9e1fbc15689f313da1f4c53a816b08661bac3ff8ac882d72b545678a63030e227c4a3863303da211c30c8003158e13240b5447188e21bda40ac6310fe22b321e9cacb09920f4a3ffc5f315991ff600182c48ff31fc456647ef8e9e298c52a47d3923a1bf4001840505890f4e01f81d283370c8c1e9419994c618820b5c185007e0b1409f814106990256282850b033606643fe80950aae157c282850b02d6159c56985570abe13ec2858acb007a1ffc0ea81d7159e1f4c048874f0c7e0abc56684d105de03cc123416b958e00ec21f8acd09a20bbc0b5812301de03cc3f787f8901b1ce42f98ac8900f298452a419b88ba066c3188185159520161908977108a16ba3f7c091049106663fe85670aae157c282850b03322b2a3f6cacd03e22bf40f94199959e06643ff8ad30e9e1fbc04887f883331fb422e81990c61200e3e4872a900310fc38c47ff8426085417747ef95a61fec31f87c50fde1f223fec4c915951fee15781f28ff32b440c18acc83330664566419b833611723f8c09103062b423f7c039158d025604a84c91595066e0cd8ad08fdb061422e43ab932629dc52a437d8c7e0abc0fa40f7959e061c5308620812b159c2ab855f0a0a142c3f784af012a12bc1d583b10a0a142c07b837d009200dc28e8ad086fb159c569834700ce011c1be87d303a90df63f9874f159d03de3f6845c812b0eac1d8809515a62b1c3f8845d00760d1c033804706fa0bbc07b81d48fef19940eb47c98f9207523fac0b5028d1fce27482af08b11fc6567874f0fe61f243f88aca8fe72b3c53086211596199401f8631017e075a3f8c03f0fc51fbe1d583b106a201340a082c50fdb2b2c0c2863103322b323f5c8c508e20f22314c6290082163c162448394ee120c52a47e99bd638246eb86688443088456846299592054c055814a8c4b18a403e86248d27117c05a83e68b0b1a4c2c247e383a603140ea47df89922b2a3eec2e706a11f6e1c282ff0de11f6616d83790f1a313a3cfc34716620d3a1e1cad507862ce41e2473992fa2512331c6cb05be10544a740f781ee03bc22c4463959a06840fc81f086ab0b44163416d8cc6118c3cf8e0d1c36381c0b6430d86aa33545668acb198208041868cdd19e11ade33187388cff198c33f468988c61ada1ddc79f08c60eea2d3c6630b4d0b4e23182d28bbb0d5434445b98e8216e21cec74107390bce1aa82f30bba35621d2c74107491a7e3a0869e86730d5419c47d786aa0c32185c35506150c661aa874105e60c622d2c35505e616922d8c35505e616c219ec2f306aa1d0419e8e1686c70bcc1aa83628bc30d5417985e08fab0bcc1aa85dd1aa50e861aa82f307410de61aa82f306f10b6e1aa82f305b51a3e005868e8d93198c36442d58cc60b52343c6630d0d16fe33185be8b6f198c2db46bf8f3e1afa35cc79f0d710ef623183bc8783118c73183c08f9f1e7c74747cd8f3e3a4213fcad304fa2c5413f47cb8bce343468b47838f0e1e0c16347c7858e1bf441289e48f872b2c14381d282572854259412982562bd409447bf9bfe0ddc700458792b2161a238c471159d1ee6632869b18c50c2656a8e2307f60c223dbc6fd132614323dacad30f670aa413e45178a9a3af20f6ca5f03da145c40782c68f630bcc1aa8cd507411ebe26484b5168212da3d6cad3050e09fa3d5c4c909711e9e56682a90f4b06a40f9479b8e9e2b4411082a904fd1a36253868109ce1e72005c3550d1a1e9466987a10f36002a3d2c33900151e861008cbe8f3f3a244cc8e8a86ab321c3328c8885e72b2c1aa804305e51e7678d83128f370c341854799948a28ec4ef479585be25e41f8479185f20fd432c478d98ca056c631477d8efa279a018c03100590c1e1838619079515ee5638695038e15ea2c3c6190aa5012e56482c70ba6161a017c02f009600b23c2c4d5097d093e310824f0c991106220896315a91e0601a802c8eff072c0e386428efb0a144ef416d9c3238b471d816c814b0294045477b95a60aa413b477787020d1a107cce7041e33a23baccd5072d0c2671382e39c6e392216dc2e305b60c22153c2a715c51dce5308ace8ee3024c36f476d800611723b3c28715951d966ef8df28403339c1008ce88ec7390c2048e448ec33a647544597959202d40a241ed959e2b540f686170b2d07b610b81ed0c651d7e7158e3a8ebb086c10e82bc8eb708ec13084bc8e9334dc3c18d388e7b102c312416d8d6a1a2c35b8e5d0d720ef439e416998ca318c0b4816d0589097e12f859e8e8f) (ReplayFast.packedGroup 6 0x149444d45818a4a16022a4cad30ace23021c5c38b11462b52038c06f00e208fa24ec1a9093901e61f8807907cd14f629e854914a123363bd8ad088d7227c23548cb915629223e1cacb007e1f0a463ca61159d23163c18ace9187132425a48c195a61ed4588877a8e931d2456748bf9bfe222c70048bd9a8634342f448bb93be2de44f048b994be0eaa089c6cb0e31030656882ab048a030411f410f821e044c1a448b7855608fa458cac915a202a4155850301060912457c01700220e623a9c7530eaa0b0a456cacd055211ba454c0b508ae0f9a452cd650526358a185c30b19aa3372450ce151c260e2c4518ad48c2b2b3c5308620885b27cc56a86fd0c2a10b2351c58914be0f2234ec69d0d460b1a277c58909de294244ec5d505850c3e0b5830e8ea31d44567489b83fe07ec57048978ada0a02449ce2b1d7a38ec7568e4d10a62052448ccc107722b2c6788cf30402334c1cb481f93b63a92283cad301be0a1c13dcad30a0e09ea241c387103e120c56a4485890a2b4a41ec475128917be7248e4b0bde38cc33847cd8716227c56a474188fe12043f0420d9d7216fa102c205041a1172348c6911a4634ba38aca6113651afe5678a610e551ae656586650dba1c540eb42a5959a0fdc1f986e705491a2634486be87830f0435f439d87821ae21a2c34507390ce619c8cf486170c2c67b46bf8f9a1afa1d9c7cd1d3d0b4e1698e471cb50e961d28741076637a241dc3a51bc91f3e1d28de285a70b4c3e743bd9cbe0ef23f0c0eb10790a4e5658acf0fc20a4c5634829832620ea411c82310511fbe44f87ee903b0e5440e47f189922b2a04dc09b0fe11a5e3f28697093d1c6e4ca871a8dd71bac569488f8e9a184430d488994be264c52546cf865a1b3a187c00d061d14ae2c4852a8063015401847db864e11fc3ed48879102094c44583548fbf1f7c5694703913a1c0a04ec4710139204e1748ac110250ee62ee83b8910b25644a54883859a0af243ec2ab15a121ae53b8a5290d3298c527416582ca2b8242fc47f09020af242ac74f1495214e72e83bc90830164016483f899a160241ec0ed057920ee37e86dd1369188e36b86229073038407282bc829b2b240a58afd029920de34486b880630344018483590420dfc570483392b2252a416ce490d371f3c72c82d282bf057c34d8ac88e2f1c5c568479d8042007c6328c6302d2057c56387b915911b1e74a8e991d5e1b1c36484a70f3a139c34085178a2e16da1bfcdff06fe3802414c70510121922410ce0106f637fa1a1c3431bfd19ee6ff8b371c010eee33d83ba903f228c1c38ad48fff1ffc56646ad92fa25644a841db9596076c57d81d882b7056c3568ac6825304a4563481d870e2b54451860882830504162480d9a5635023eccac718761f622d5c5ab15991ff64be8ac88b0f298c2c347f98a5a094457045f5801a0cb401985f48fd700cc1a447df84fa2c4413b47738dfa279a2c1ca770b0517d615e85710059141644f848392b2251a0d3cad10a8e069a219c0e103a10ae669b87831a71090e565828703a908561a68b2b0695084e109821515c10746058862a82d7033c06882bc812310ec570403b890605ac01d85650ace13cc27d850b0a12024428240a1826e17d2048cb790fbe0b345698ad101420ccc04887f909460ae43e940918fd620345bc877314aa29d436589ef13da199404881d115a610cc5658acf0c221ef407b41d195aa0f2417384710c36192c05b81d104861bf406387fc901b1c6c16147eb86661b2c0488acb0e322b34423880c8beb17d416247df8cca1dcc5698a47113e2b543e9843f05ce1fac3ef8acf0c422b2c0c2803f058a1f240fe8acc903700fc38948199c9a3af472e8ead077a20563e68e9c8a0b142c2828acd03062b42408c0b50ff51ffe26d8314890705ac01d85650ace2b4c279850509f6142c28484830e9e2b3a3fccad10e36028425146f796560f22241c4830ff218c2241c48314c22b3a241cad3158e0ab431f82af1326120c37b8ad30006199456382ad0e561bf237bc6f70589120e56982ad0c7e0abc31e8091059a00144f9848315a60ab409687ff113e0f1c4088aca890720540da8475090629541f8865905660b7c56488171295205640c88ab07e2196440a83ea9033295453b823f07e2196440a48178fca1c7a40ac0b705be2b242c284a0902311c407b416b932605aa175c145161e051a0dcc8310cb105ae01d82cd0aca13cc284816b08ea0bac56381b905d21ffa0dcc5050a16204456581b9030d204631887f115991ffe19986090d960f323fdc3ed165a0faa175c77305d61fec174818715951fee282850b15a2060c5664187830e26d2176c8430e710bae282850b05da1424279803b0fa60bac3b982cd0aca05ac23a856715a613ec5658187136a2b3c40582c30cb602dc19983ed0d960cbc38c47d395aa0f3458183c685d70b342b2816b08ea0b7c4a2894b108e1b2c175871915950bb63fc863085d7141428582ed15a20bac0c18acc85db1594166816b08ea0ba44a586cb128a211c3b98acb007e132409b82c50bea1fdc4da42eb830a2b2a0b5c16b03732984567416b807615942b38ad309e6141427d850b0a122b3c3a78acb03721f14563816b030a061c4da84c905d200fc17687c9113e0ccc3658719068e211c19780670e720b1430e8ac88373)))) (q (q (ReplayFast.packedGroup 6 0x1e603c83f082c731940b18c628bef319463189b902d1139e16a85a7094e17dc1cf84e70625084e10982c48fbf001434e446595a61f7c23280db044d22961758ac887d30fa456442958d3622942734285904a0a144f4428b904a258414a828b11b921fe43f858492f320944bc49f99a6e167469c49f79a6e34e44b5c25512d527d64f8882513d127ae203890093c3078c11f4145856e0512175c0b5056e0baa4eec1af032a06b43e342579a6e34e415c825704aa17aa4c1c1fb1305276e1d98eac93af241c322433780ba0cda4e9c283050127466ff8e01117e24520e2c1c50c89273e41888e693672b3466a82010b611fa66608acb159a335410089b28b832b4c2b885c08cf7257c33d87e8939b390c7228401080e2b8218bc38305de0fc214dc51b062d0a1614d828486ab214c1aa8e4c9397356c471407980f20506033814091f333c44a1431f863e23e24e1c8531c92205434d86c69383381c4af475594c61d5452549bd807e090a4dcc2d10d3926ce1cb851a862f346418b431d86d60c724d8c1a30be5206670586ab128220dc71586c31c7620624d6c51b1a3126a62c783e7060720c418149a58a3617a24d1c383072711741c943559c8639143b18354934317dc27346678cce16e433488ef0cd524766f08df28ebf25043af4355923a0d524cfce0712be389a4cec6fd13c9206640c86b687270fc41f682f50725266e6ab8344932302d4060498f98722b1c5648c4f0f7216924c6c85313171b0c4c4c8151d5a3af42db86868bfb02d42fe40a7814e18aa4c3c35115f60d3a2f0c5e10b71038e07180b102891cee36188150e761ada340ceb513ea3ada2f7ce291c6e17bc3408e4893070a3c0ea497f81560532367c05501a21b3a4b1c2c30baa16ca447c64d0c960a4c4b143e9816a0baa0a5cac905be25dc0a5840b00ae04cc1f4462d858618b4447497b8cd219aa4bcc88112c103fe1758ac881fb03fc07e834890fb34dc48c8d3881df09dc077851487ff2b4c110887d04ed05760ae83ff019922de45b8ad092eb0e5421a86d892e72094440887089070e5424141658442087c31e4043808605924b8c97d129907160e2843685fb186453682fc92df2564322496d84160b1a4b5c919058925a63b182c512cf390c2028e449173226445c4965832a012a485c2cf0dbd083675e8ea9041a1a1a405c80f12151926405882b0c910a161428960927324e421b429f95a60a0c14f827c8c8706f432149638cca07624b0c875169e21e248ac881058d228644a897712991a061fd8e208a4f1a04273416586920d340ab8164862f228429383168d8f149c363416d9142149c0b647b1922a309c3d846b78a4e1ada335c8a10cd50bce613891505e51aa645086a889d722842754319984e245418c45a5984e24542d245b1984e24542d84363984e0d8a2f0cc27122a17823eacc27122a1f521d0cc27122a0e8216dcc2705b5146e48a851a8d1f2454347400b922a002c6858d20894f149c25344e78a4e139a4afc8a11c31253e48a8d089287245468349419142386a481c90306a124ee30c87c50caa071432246558f8a180c49d86548cef19cc33b886e8eff1dfc438493d851a11e2481c441120524ee483893988820d22073c03501cd24de11d826113c91a3621a8718867b24544508c27063219ac491833c8d0f149c343868c9267117456a4925924a09d42e584d5159924c648a8c2706c6146c3d083a08c0b18141a2485594c22152497c38b113e0f2a496c0c70491015e0428057028124a656881a904912496240847f0ae106760ce81850c6121a644f8868924719ec6f545278a4e2b42490cd310bcd246e4ed89d114a10816380820505dd097e130825e9233095c56844798c4211e4326491599fa088467f4913899212d23e5cd231a5e1f2a1b8c03d06e20852488c8151d59243e4218845058524360d681950df91fae21f87ea921727c44dd49098cce16e2483c0431595022605983890111241656982ab107209da481c0430c89032e01e81d48187030c0658248877719c41dd490187de2c341f847d995a615b43ec48ff9a6e095469c48fd85560a1c069856705012306569856d118122f62a085f28fb32b4c074877a86f3309c1bc87d88ea3346469588bc844308843a88ad2916f02d445b48fb8f9e37da47cc2bd01660f9a3a6c74b0e9a0b0a47bc5670d250de61bc82db0f723142349c4c9096d011e023803706990d56202891706a90c0618085470d2523d66ff82531c0123ce70581ef1bfe380445f8ddf11020ae4478c3451a82355a477cdff110e3802028cacb007a07540288045028d106e365841b066523b61c282bc91d7032416248e9817208fa473c3e716720fa2472c45d0f220fb405582c4914b3a642fb8ea91d72169a1aec35d06b20d321b2c95906c9161e2c38ad491270f1404083cc86cb186446e4345914a0d1218bc8a50d2234c418b8d450d3e356c353836509d61f3c3558df7106e382c3618e1b11261ada2dcc8a50b71238e45283648d33229434c48df914a0c5a18cc8a506310cf6452833c8e7b2b1c3f1873c8847107c21183e691b72b54162845d05ce0f2a0d3c1a704362b4246cc54711af02b41f5435586aa0b1246ac7830491234e178863491a30fb41f582df106221e2467c0bf017a0762073c0e700aa00b23b8c3cd07920b9c3b848a38a46) (q (ReplayFast.packedGroup 6 0x2bc0a2411593722b2a088c111022a074a107cac918a21e341b1420799ce33a4566820f040d26c6568819f0be526be05e80c50fd9269e4688ad1016a163a303c3830c0d232e53b88ca932b0fb416f886e931b07f4029851c931720bc4c0886e8b8b06ac4f240d195a206a42e2402d81a200b22c9c8d50b2526262518a4a92b713ac35541f78dbe07da300c2b70c01253e3a7846a92771d3c481ca630d01016615e805908dd081e10382c48407080c57048e19bbe07bc6fc89150d4238ec35486b5120516e627581ef1be616e22c1c8990b05208e4be890f05b918b615b846e87bf0f7c31647fd95a20adc29f47d18d1a1dd63d088f887d32b2402d82b707d11d1676285b68e7f02cc3fd431f8e761f3c18f453f95a214fc0d4823e8e0f345c34cc80d1335170e26485c28d1b0ee43ba88fc8b73270423241238526048a1f4cac908be0fa2273ce330b721a2c34d83bd09cd10ae229842a8d03293c5be8a4a81ab2b2406a8ac9056e02d422b86288c7b09d431e465f8f8a18f232ac7cf10450c7e6fb831e8c933a547198e3b0d6a26222f1ce0b0d51170674a86ab106e377c0f789151c7639344298681131516564de8aca8a6720c44f2422995a608a4070827688cb3a5448a8e3b0d6220dc34c439f881e230a189c39f062510ee02e871c880b0e542024187830e060a216cd2305e5105e3e28360882b20c441788a8880b115c04a4213880a084a1d6c5d308950e8e56987e10a010dd616f809486bb0ca44894359907637da18fce0b0e890a36112865e85170a442c041ed891215bc1cc81d0821f0e744a740958a820252021c8390ffa2532008cacb06ea004402180ef159e043c56681ed05162b442a082b7016a088c0d1823e85172b2439c41ed864e0cb420781ed07321d3c565803f099205ac5688541044a15442f9847103c21f243fb861483db2b2439c41e595a205362a082231361043e565804301de00fc1ba84c90e32178c089843b088a253416f897712fa2b240f28487091205ac56684d90d9e15bc1cc80b10a66043c0a641e595961f4448941798fc60b12077c3290d19010e563801106ea2b2c2648a1512b2010c4cc8487168212242568acf14da18643e2865503da24ec1ae8907069219241ac8ad101de1924563895903da241c53688a112ee20bc21788e110f22b3421686b90b2903be2a080ef082a10bc2b5828d127a08443a682c705921b7418f8593106224da077ca6d129a0b7c4be8ac9016a03bc2b5828d127a084411082c70dba2b342c987830e2d03be1d183ad07d9010e563895906ea010c194894680872b2c3e8891280232b2c26487d115a6010c01f824300221192021cacf15962b4c1ba87d112b626642438b41091212b4021821f15a1010e56389590c3229b456984c9142a1cfc564897d129a0ed42e080ef0a2a09dc1458293051205e421b835d0c8a1c1c2c2890700860b4436e83490b26105c217841515a224dc0f2856b106227aa4adcac712b22b2c4618329066500460088acc88cb2b4c14388c3064e11940f18acc8e7f2b4c41c873f1599170626d8acc876b0ca407580ed0ade230a1bacacf108e2b2c2648375076a1a340898332876b1d3c5368847158e18643e28959086e191449d890706921824217893c86eb256c2888489090e1f445658ad30b822b1c4ac8acd15a214043f08332868b0dd41da42798fee18820f2c82f126e0d141bb8871037a06ec336401195a612242438acb099200fc2b88279048607940084989906e1a2c500495b908e2b2c3e88912929f0ef439d474b91c613ac3e786ab1bee20dc70587450e751a76632869d18c50bf6567874b0f8a0bf24a0c2db072d208e6fb87b39c162452204c7b315a510064e0895f117e19a415c89088427102420082128fa315942578acb0fa2044c19947d18aca1824563461d870e0bbc1f6453395922b2c0ea87e31136078c0f285330292102c02b861c8ee338f472646999c4e1f42187cad5087e1dc2009c013002a0c3a2fac1810312208a008c011001e17d21d2c6990749237e46f83a48d3f1a6434f44a791be1a7a1cfc4a7073d0dd625383748d5325043544943928238b248ac9411c550ce619c894e86170c2c4a748e39aba238a47eccf3128523462a58ad0829725f40a548bd8ff62342071c0e315910ffe3a783fe8c9326543244829917a2b423efc21f11f91a5e0d28828852f0a4c14b448d9332123204dc0b9013517be34b8ac880bf017402f418b8cca062a2dcc5ef06110276039806901390cae4c485b882d3319463187df02d1039e19580e68eef00f43bb48e194da2b1c3e2861912b62cbc21781ed0ad6154c49d8427135e269c49b89e90ef223843a681b110dd1f563ea85b88fa3393471b89c286bb0d7456347c18fa21f042724903906e39344c64345922a0d121aec90306990d66563835912060d72504cd410c09191e6918750868b109c37e8647058d0bce179834483db07b45634a05836a0b0a501c6ab1c7620dc7268a0190a61cee7528e950a9a1cea2ddc51b0b7527fe5368364931334343ea48279d4a15343618e951311139e40a8e991d5a3aa475e8eb90b6e139a323c827101e191a4fec26f04e608fa3a2c9410e8a214a171c2e3077927ee23885509373076457a81d692c302dc30f430d861a250a448c8911285257e704895e91bb2b3466a82010679) (ReplayFast.packedGroup 6 0xf6c23886f7040a0d0422e40818c120ccc36584c905ce179416f808114490d064d781d686432b3402782df143e163c4d882c4854f011c152807b0a1213ec2858ac7002601a415e83ed007604e409e8093087e04a2152c56715a61d3c35e426184c22b32109c4070425020656a83f901020f22130cb4302b106ce56a84c9007e1f24373830e822707e4089415989b60c8c3d5414b95aa227c2c34113833e07ca079cacd054a1172045c0a3011502c653086cd14a901ee05580b100f5032e238861480d3142c00983f900f500a62b28029113e1824563806902260cca034c5650052227c4238739159218245638acd008e142427d850b00d205ac16e832100760b7c05583ed010e1c5a034c0690aca00a444f88470e722b243048ac7159a13ec2858ad113620adc05a803f0f3e052c16e40698aca00a444f88470e7218245638acd0a1213ec28586cb0836198c23b8a26802702c40094029959a159c569874f008e142427984fb0a16159456a80cb108e12a425780f302b21f1431f82af00522b4c3a787c50c7e0abc4238321159a1b2c23d894915920b7c2d48a1f058a1b7c4d7834103ad00a61e2889308e200ec36f817103e60174014835f03560af403481b315a61d3c3e2863f055e2b342d489b1058906ce56486eb12fa1ce423d87e7148a28ec518853f048a25744aa850d111e112c3c482a682b313cc28480cb15aa2b1c3e983f900762b540ac808f081d056621f83c481e72b54079800515aa2b4c3a7865f0f8a0c841fa87d3079a06cc365879102b103ce56383f50fa5032e56a8acd0ace2b4c3a7850909e61594065800501e62d0c51640f381e62b5428484f307ea1f4a079cac70cbe1f141fa81b281972b54566856715a61d3c023850909e613ec28585650aae157c5a183d70bae2b1c3e284e9055e032c56480f300aa098426a85ad08c6144c18a85a90cb21b7c472849314361144239889a84c303cc2b2856709e614245668ad304c228ec51583330d960f1444984710dbe132401a812684c3264c5a185650ace157c2ab850b09f613cc2848047159a0f5c2eb8ac701962b240798ad30e9e1f1432f826113622b32130c261142a1eaa130cacd0a1213ec28580550592132401a878104c228c423a834d045a08ac001837a84c3106c1a441b3878e0f3423886cb0c8a071421b83330366291451d8a3108ea08b4115850d0ef209844b640f38bae2b1c2b280f30ace2b4c3a78a31147629145a1855f0aae142c27d84f30a12011c56683d701962b243e284c9145a1eac50a863507ae159c56685d7158e15945a1855f0aae142c27d84f30a12011c06589b1159118d61a6800303fa013c01e837d0fee06ac1bdc50d0efa097a1a6cad508ba06e43984157878a0d2423889d681e715942b3850b09f613cc2848047159a175c5638ad30e9e1f1456a83330d960f1444983cd08e200ec26482bd009a01a422e86d306c1032e569874f0f8a13a4157865f15aa2b4426480cb09922b44569874f0f8a13a4157865f15aa0b2401a834d0692055c3658333145a12e45228a3b146211d450a84d1045a08ac3be89e70c42097c2388003078e18d422e40cb8f7a1324568897d15aa291445988b5147628b425c84db09a20dec50a8ad1059a08b415e89df07ca02cc418819f03c20fac122845d05de03cc065437b921e0b0c23d81b50d96112c449804d130e0dec31a82528f7b0ccc36584b911260f3402684d1058a0fcc31ac19f0499175e4008ad487af159c569874f0d7901ee01d82bc808f0c9c5a185650ace13cc284807b159e175c2af85570a1613ec023880115a90bfe33281d8824f1d3c3e486210fed011e0938a310c6a2b4c469874f15aa2b1c32f87c511722b4c3a78ac70f8a18fc1578acd05fe20c41f98205008e2b1c5668ad30f8a1d3c1eb404788ba13243d58047142a1ef40fa48b9878e0f3423886cb0c8a06cc23a822b0c411ef60d5879887af006c31f82af0f562854268879903560932093cad30c6a1d3c3de8893079a0f5c093880115a9049e56387c5159a18fc15784c9024e2b440cf823e8fe70abc37147bd8d960cca35eca610755175e03d82e515a90a960cf82a4875722ac1d5417195a61d3c3e287f282b311ec5644109959a136c4c6407b959e28a4174889f05ca161c563803f0ace0b8408481050a1213ec28585570abe2d0c2eb895712a61af451a8acd15a61d3c52f889f1172264c4f68ad114aa138400387bd0dd61bd45648659136202d40ac80570e2e021c0b882c515c2013c03d85a8946b078c3d545d78aca227c19941e394be132444f8587158e00fc566899315a226d43fb86df03c2078c2eb4a2f8dae26d2516c4d50f5528a62b2889f0c122b1c00b8015081e044c1994a2795922b4405a82b7136218a2512c9b10589097e395825f058d180656684db00b61802511c56711851896563843f0c490206040807307d90216042807507d91bde56a86f7078d288656a80870dee286a3e8c5dd159a335466e87d0943f007c00c80ab08ba0fb250ecac70c32256421b4a1b810e01fc1e34a1987f202ac0a980cc942f2b2c563803f0c4a1c4a507c3790bba337447c86469307260c5654a0d9d7a1a1e2db86869403227c52549eb93923a924e1c4d508fa17e2261c4d1098612da4dec4d1096d0c5e418831692ff2b240a9897e9373348c3ea41459592))) (q (ReplayFast.packedGroup 6 0x101e4cc856f0ea6292a202c84712250b8617088d287af013c0fb43cf95a615b4283420d9d2a08321d8c22d14090e9e72287630821083674c820c870b1d3c5308a5086f7241c1a5420d9d4a153410643758b12167a029c05308b10d7e2648214868707cc0228314868325f416e433987f20f2218dc1ab06290c0e56584c90b290a9652f8a00854312242e54299811e0a3214bc84712e1098675e8ead102a214c109c3fb1c99078e56a838505ca0f2a0d9c00b1a4634743a886910f96238c4cd869f0f9e377c35385b883330b7c22b8948826b2b240748457072a2b4415588a9080a02d4020813502e3030416241398442087c5284129906220bc1f5401380262b2a093c2df12ee0fb204dc37515a1020636184e680f7392c34d4069921e1ce2033cad1016a1c5a023c74f100d00ee0cc8ace8027004c567402d80ce14a2014cacd09aa1e442d48028802713240094029959a1b7c16281a10fd9004e0148ac90026142c3978acc8053004c01485670a1213cc2858b43159a1354016889f15aa2b3426a8ad30e9e0b9c01d863f055e2b44494853f035201dc36f81f280771f140d98ac6805b25f42f240138aca00a4174801302962b1c56a889f066600fc264895312ae1b2c2b38ad30e9e13ec2858b43005a2b24375897d00d21ce42f28847026e13940f1402d8026159c01482e902962b34563803f09920a9456980470a1213ec28585570abe1b3c174814b158e2b54531889f15a217cc4d881a302d60af4146808b08e218ec09386df04260d7a009c2a504c237ac0148567008e1424279850b0aca2d0c0098ac9189e00b42b2856715a609840098ac91d8a3a94014854d1d2a395415283fb1c660d347118d4d159a080466a8c4f05b6177466e88f9067234743e589cb1bae1f3c0058691094e37ac6fb86a109d61aac41b86c313260ba453086970992348c3dc850909e633043f48d190ea200ec01482610aca004c2a68ea51d2a395415283fb1c66159c569834d1c4637ac6a68acd0402335462782db0bba337447c83391a3a1f2c4e58dd70f9e37dc6918d191a5623cc48a8e3b1c9a214c40a8ead1d7a1d444cd8ddf1be6002c34884a70d4213ac35588370d86264c1748a610d2e13242ab855f040a3b142db82d5062626842d38eb91d523a6434d8309138227441a18613024d00ee695899b0dee23cc6ef8471122a37cc01d8a610f7e0d0c0fc8126807738ec4e084e70cd619a41958c39007e0c3c093402d958e30ec16d8cd5159a38cc1748b2b05ce1fa401d803f099225f4569874f0cca1fdc36f86e701260c3c16e8ad10dc2132444f85e5005a1354566402d93261fbc53a84c9007e15043518847113e210c4228a230bca12d450a850b0aca1824199895712a600b437584e5136a199436b83d305861b8c18d82af0de61664299402d959205ac0e8809502520af409c802c80773b14100833905b6177466e88f91a3a346469885e700161a446a689cb074a264c660854d14c23a544be8ad30e9e1bac1fd8ea51caa1c544da82a1121a27bc2fb8647133620ec6fb86a10076388c27586ab1a4620dc19585a50d8637840f78df3122a38ec7268853102a3ab475e85b705aa0c4c4d085a71d723aa474c869b0612375c20040698fce115201dc89f0fde29d42e44013959a0a9413080290ace2b4c3a780470a1213cc27d850b0aca155c2af808101360b24422807b00262b1c32f87c509d213241a681b500d2159c569874f008e0a9404d82c904c221140098ac70f8a13a4157865f036a00a42648081159a142427d8557168600ec0108a1f07f20b7c32c81b90e3a0c0c3d581710bbe0c1419f81fb03a60a6414b4069857a01a41d883a707f208140b8837d095e134417783410bda058407c80b086830d3422585911362236a034c65903720fb409682df0e3a05c403486f68163233c22e4069811a1b7a009c07b0a1213cc27d850b0aca004c03482bd07da00ec16f809312920b7436583c881372b3402384fb0a1602c456380130d9e0af404d85f2854f112416184750cc102c62b2856715a60d3428584fb00522b343a787c509d20abc15384490cbe0204174850909e6155c2af82e714c20d041fc820502e20df422d84d103560bbc00380b1159a11244ee8a6115a61d3c3e2865f147611d44f3822b04be000c4d882c48163198419980b1058625744aa8a75045613944da43418dee0dec1a0847486f711c4224866106220b0a1afc12d0cb10d3644f8608868311c418842a78f8a1d3c45a87350c1a02dc26482e714c226c4122876f0cca1b44162891906c1020656682a50ace2b4c3a780470a1213ec28585651686015404082cb116a0af4153803b0f8a183450f80f705be18c4264894503ce0d7a040c047054a2b3402a807b0a1213ec2858565010221141a685650102011c566805500f600a428484f309f6142c4228505159a2bf402782e713620d04122434d958e004c03482bd07da00ec16f8139027a024c1a6894886bf211c25c434d8d9604a21a0c2c5064301fc5104081808e0a94566805500f62bf413080290ace142427984fb0a1615942ab855f16860a9c04081e7047d020656987c50e9e197c2248acd009e015402e82e90102227c51d8475059a08b411582bd0a1a004c19084c90f56243438a884706760cfc4f68949089625744aa8a0714160f3c44681cb038e) (q (ReplayFast.packedGroup 6 0xb6c11782330462313c18a84110286163a11acad507f6388c6eb8547046a3a9469b8d41133617021b3c659189d0d5e2648acd09b60d9c1ab851d0fba1b9c36f80ad0ff50e4e22f8c4e836711940d983779246270218bc5e91336377c6f981b388ca1de40d9415785ee156c20f84290ac2106456787150a162b541108acd09be298456588ab0f9a264c52888d102ae28b424c8423120208e437385a882af2b3c530899314a22344691854d159a1f344558acb127e24ac74a89351bae35346868cd50a7e346c1008cc10fae337447c87cb13961f3c76284c915aa0fec719868f0d22129c7778e231d4a1d1c52888d11d2a375c6a68d0d19aa14fc68d8acd159e2b2c1008cc10fae337447c87cb13961f3c68b873509922b541fd8e330d1e1a442538eef1c462b4c2e187c50c7e055c1748697072600fc4c1834b0e6237ac6fb86a111e613ac48a86ab1c7639341ce86c30d920c4c29385b71d7a3ab440a83bd06120c5c3df83771382112c6f986851bbe313c4cd82db0da50e4e6eb8d0d19aa14fc68d8acd1596080466087d719ba23e43e589cb0f9e2b541fd8e330d1e1a442538e23159e30e439383790fd2191c2f4899b1bbe07bc6fc89150d4238ec2758e4d0d6a0e7436186c90626149c2db8ebd1d5a20541de830913a227046f985bd1bd624241b888ff0725055e2648acd15aa2b3c400804d0692055c48380350c82122c33c830707ee1174295819f0bfe14bc34e806500bd1d1e5638c3b142e20041bc8293051e0ba43f486f5062e1a5c3238731133637ac6ef87bf03de37cc3528915138213ac71d83090d5639341de839d104d0c5e56685ff0226017426883170e391cc62648acd09b60dc4089839289bf142c5678ad30cc50bde5668acb09920bdc6f583230f790bde6eb8d4d1a1a08842858ad3159e198c66a853f1a362b2c1008cc10fae337447c87cb13961f3c3478691094e345c3a3899914c2294446887cd0e2a2b542f383fb1c6625f405d8ec51c4637dc35084eb0d561d8c423832d06460ca417b8e5501661cc424c89d913aa0fac43786e709bd1d8e56a8999159e2b4c2f383fb1c66388c6eb8d4d1a1a1a3c66a853f1a361a4425386631596080466087d719ba23e43e589cb0f9e37dc35084eb0d56345c39a88f3122a38ec2648d230f9a3b147778721096e2d0426d810f0e623954217892b127e1d8c0858607189e0b6c3f486470bd2266c3d247bd89b612da26fc05d09bd1e966ef87899be61df64e087798bca38023b1c4c915aa0134400835106922b1c4bc89070f8a1904322858508e20c1c16883f911b51d7e56783cd0dee1f4c3658471158e25243e28311121d1d1e7628acf15a6142c38a8e2315aa34343478d4d1bae172c26d84d51bd6198c4558e3307f6335429f8d1b0d22129c5658cc104020d743eb8e5519ba23e43e58d1713961f3c6fb86a109d61aac39847359a4634aa330c87d0cc11cc67778e95106e1cec69188531a563934479875e8a17142c2888223044a103c4898aca8e2b227c3798715113e2b3c49d8ad28e2b1444285891315951bce42383290e711b8e75686c514190d3e173834e8da71f443a887e8841b3ab410646b7913e222214ec86f053a21da2c3cacb006a161c05081d48d472b5471183fb11c11a7656686e70c7519ae19687808ca70954329466393262152330c2b915a2000c47f82c48cbf036c01988408c772b340f98aff03e901d603a8083048118d611385208bcf22ac2f34631843e2b42316c56509120ca425a451f8a3e000c1d3461b87ea0faa18fc8e3063d18261c386588bfb0e1c52540a3811a028c31545fb809e0522230c4610bf517e6264840f0f0917de26884d915c105c64688533143e05c22d9c84707c3132401f813686e717442d9417d915625dc422817d12a10986691875082ff389c71e86b5106e1b0c13086b682fb264c197817f02fa20141b98a1507c215b43498aca87c329dc4558ad3008e2b3a1bdc0750e2d0dce1bd88450bee0cbc365882f12ee0f841b984c9159517de4228acb09922b3445581b5105e25dc38e832f096e004c0bf817d100a17e44cc85e7159d0dee4558ad314ee264c0238ace86e721bc43d85b306e60dea1f0c17f02fa2014197856d00ba17545668ac907c21b6a20ec49b06290f8656480e9083a0f843a345e794ee21ac5b18a488bcb270420088811bfd177e34d83fb1c9102165648541016a0adc2c78147010a0b122ebc15f0199172626a847d0975170e3a787c50de916e63498aca88ef2b5456389590f8a186423b860289af284c26b45ad86521a4a26bc98509ad16a656684d50f49169648383da803f007c00c87cd113e24cc3fd459985d20d222c3cacb006a1f8a2afc1ad034a1e3434e8ac88a9705ac41c8443158d145614987c50a2914fe18587d719810cd6483833480b3016456642f387420bca29bc939158d0e861d08a0e876b2c541da453394ee269a294c62d1599044e0898acc8887197c56943918646170a145c44305150a661c882988117033c0454509812628621d3c3a71c850a7e569821f053d141e011801f040d13ee157823e89e717f456444e58a8a14dc44d44a99382043a249cacb0852101223bc1c5127911ce30d8ad1016e0aa42a5823e88b7264c435410f9d2a043a22ac0bb11d110de168851e821f38cc3458309021d10460f9834311d5) (ReplayFast.packedGroup 6 0x2b4445b838b016a06ac32c80c1048a12f422e89f10006231437e861306c100b6566836b04da1184070813b062a11640f580b9023e20e401681210cb100b61fb83f507e60fe43808205005a1174262843d00920d2a09dc13b027a239a245c0b9116d11de44f883288d3266450a849513d1119e4cc81ab0936278a232cad10a8208fc45b896088a71c8c20c444d815a2b42214c6270c3d108e1bf86de863b1174173831c8833127c25080b709f500ae56682750056136c2e5441191a215045284393833e07e431d437f95a202b411f8acf11a215041c241d38cca074a18fceef04c20c7a015c27500562b1c06f80d30b962b241bf827501ae0b341cf8aca86ff0dc429c840515950dc62d7890f0baa1c72015c2750056230c565402b8056034c56480df01ae09d44238539128a172c20788b30e3a0b3444e402b805609d41ae8aca805709d42e5837104e209d4568899306fe0e4c138827506d60dc41368e3315a20dfc777834d15aa30e41bc85dd06162b243dc8c4f0fa234743e58dd71c46348c20883fb18720de42ee830b00161f4468e86910d3e13542a68ea51caa3b146f58e95108e00ac193871d129201742ea86cb19aa06cc41e8751059a238c15e87cf00d637dc47086a109d61aac41b873b10a6393471d89151c1603cc28385ff197e0bda208c8c315950e4e42a8ace86ff13544c98a151592150440e8521159e16243e2874f0726211c379871d0a7228ec3cc88b30baa174c161833b06fe27a21c9c8c315950dfe10c825e86e330e41bc8ad106d6038472a8e3304ea09c41a689931bae2b5471185cb07f60dc413a827101c202741cf8aca86e33bbc1b888d1070a2b3a1b8ca150e5e348c2ee830b00163b146f58e95136222dc0d581a303c212f41cf8cd50fa2339c4f98cbf1a3a1f2c3df83970d221a7c28d86a70ea21d2a1b5c8ab132629dc0238ace86af00f40fe81d483b3031c06481d8869f06fc43c433b932627d219ccacf0e9e167a197c36b069d0c6e4dd8b5d136d0c5e4a48b73128d0bde686842c848f08fc12380770dbd0bce18d862285b3114c4d1429591a213ba08fc11f00560af20b4c8ff02d10a165678ad5113e298c23b424391fe17ac15c423b95aa117437b4239959a11741a1804f09b208140fa4237942a12ea104c20915c108d60cf892c8467169429b4053959a07f402942078f6234342f483790d1a191c567860505e621f415c8005040d08be44f8ac712b20d34249851883970c8c56684db096506ce66a8acd158e30e43dc893082f708dc0bd414389920c8c1b8413989922b3409c8ad081272b54049833880730b1436f8039048504e6009889f15aa28c45228a3b148e04e404487df02861b5456487970f46249406d856f0976150c2028a15050a25f40bbc177039a1c2c3264177959206cc16385d302ee21ca0d9cacf03261b743db817b8476167a0bbc555093e072c163415786120a520a1c1390a9103ce6ff8e0106760e0422e892e813f004c2e4409d95a2068c414406585d21bf44c989b480c31c5428582f701e6211c194897d12921b2c1918deb1bae353419784af0de61f346868acd1596080466a8cc10fae337447c8d170e6a3bbc71983291caa3b1429f8d1b0f96272c3e78acf1bee23cc711868f0d22129c35084eb046a08cc4cd8ddf1be62b541fd832d108e055c75281a900c20adc6918c4f05b61fa42f481b280c3044c56a8343062a117402e844b00c205dc0a1805f00c601942bb84690ae605ec233406187da02d4056805f11b60b14129806105ce1e7c04f803f0139055e7118df70d4213ac56a83fb1bae1702079c50b159e088453080f311a2264c52840f382ae395456787150a162b541108acd09be375c6a68d0d19aa14fc68d8acb040233043eb8cdd11f21f2c4e587cf1a2e1cd445587cd0d1e1a442538e23047203cc0ab8e550e2a142c7778ad5159e2b3426f8dd71a9a343466a853f1a362b2c1008cc10fae337447c87cb13961f3c76288ab07f638cc3478691094e388c21f8ac718721ee41bc8d230fd21b4c2f4899b1bbe07bc6fc86a109d606cc6f985bd1bd60e4c3ea40f381e62b34565820119aa33043eb8cdd11f213243238d410fd234dc43e88ff05b60de41178231189e30e40a1803f014207d2079c99b1bbe37e435084eb1bae353466a853f1a362b34565820119821f5c66e88f90f96272c3e78ec509920fec7198ad31dde1bac0f7846506ae37ac6f989c11bfe38041bf88bf0b2222042f282b91a82266c2e08ea509aa28b44c984d7089a126469187290bd20b643f480f306ce0b6a11cc1571caa1c542858eef15aa2b3c5698acd09be375c6a68d0d19aa14fc68d8acb040233043eb8cdd11f21f2c4e587cf1a2e1cd476284c911560fec71987cd0d1e1a442538e23062e2b2c11086f50472170c14983ed158e0fe421f881a862f1cc46f58df70d4223cc2758411087e30e41bc8d230fd21b4c18b44119c660fec6eb8d4d1a1a1a3c66a853f1a361a442538acd1596080466087d719ba23e43e589cb0f9e1cc46f58df70d4213ac3558d170e6a2b3c47989151c76393442986891d8a348c20884c9007e0d2c74a88151d8a2b342a686c50d920c4c29385b71d7a3ab475284d5145a16a42d5849900f1104661c83790fd2191c18b4233959a2b2c1008cd519821f5c66e88f90c8e35043f48d3710fa))))) (q (q (q (ReplayFast.packedGroup 6 0x39546278acb040233042a6847d1d4a0bdc6ef81ef1bf224543508e3b09d61ad4726883710a61b0c40a8ead1d7a035c42c88491d8a37ac70085b71be60b544e081570689035e5648b69132611f441284d70e7225245238a3b14621b2c07b81ab13ce1c7c2f7886501ad03de2448acb09920f941bf840f0b0e15ba079c06f158e2b240158b69104a135c5658993159a20c413a827104da09a420283910e7225243e680f3148e28ec5188acf0f8a04845648739148e252416681a30dc203dc41e864f0baa114a090c0d70d962b2c26483e506fe103c07e8587057903ce0378ac715922b3413a8acb080a25244ae83910056209426b827104da03cc16681a30dc220f45678665055a175453083390896167412440f39caa3a541b58e3300de2b1c1a68ad507f6388c66a853f159a2b2c1008cc10fae337447c8d1d189e0b6c3f48d191242002c3488dd70d3e191c47187cf04ea2b241c88deb1bee1a8427586ab106e10144a486cb0e720dac1fd8acb0992335429f8acd040233043eb8cdd11f2347462782db0fd234644908e3304ea09c413682691d8a172c1cf891309aa01ac18f80c101e5035e56787c51592264c0d581a913ce205c0bb406f81ae036c5648acb04ea2b3c3a7813d02822b3c530874f01ae036c5658993159a00ac13886cb00de1adc3f788c90ade27140c3812080df1b2c03741418666227c031806e827b2b5435b810f068101be1b58993159e29843a78411159200ac4128acb159a20c413a827104da09a41e983030092132401f81f903fa04841668097034615f4202837f047e1bcc41e8039016e1f342ea82e700de162c250844b068e11c43c9888b08f1048606b8571081e047e1728718821f15bc20240fd92b22b5420786f081eb2564078c6190cd903262c2845280df2b5422e88d711b5009e5668ad101a201bc42f802708dd018e21f8ad50d96227c4a5405f959e1d3c20b402d83262592015c02d189e0b6c2ee830b0fa23474564805f01be06cc68c8921187233045638cd5159a2b2c100864711c61ee417b883b00161a441d280ed005603ac2b78eef0e823b144cc836b1c6609d4138826d04d2018c6f58df70d420324078874f159d03c64cc82a481932b5471183fb09d61aac2d684c9142a03046eb8ddf03de37cc48a8e3b021e27046ff8e010f7e094c4f985c506fd03060ec88cf0491018e566827509b616b202fc02b04d2017c031809707a5018e566805f0192018c01580d704ea047c3498aca80e321144c4406381b600ac06b856f04ea09c413684a5095a1c7442288430182128c2b886b700c601c42ca40c980be036c01580d70ade00b4564827104da01742ea80c900be00ac06b8acd04ea02e408f806281930c540fa84a5095a03042b8800100e2128c35b40c1859a16bc23a88c70eb21a02038cad5087e042c07e835103c60fe40a080c90491018e565830303c21a4a02fc02d1592135c0608e55189e0b6c2ee830b00161f4468e86911d8a00ac1b58e331d2a09d4138826d158e06cc23b8d1915aa388c6eb892107f61a7c0908deb00be106c4a5894505da1bcc4aa88450946018c038805d0ba621744258e010d4e13ac355883701e20c7c07a871f0f821bf43f2870b039a0d8207ac99913ca27a40d5821907ca15bc5158315004a26d4252859880e325544ae8ac90de6135c4cc85ef0e3e01c450880f50f5e2b2a07ac5ef159221c44f289e903561b94270887f0831018e0168ac900be0bb44a2884509462b1c379894b083604846f5836b08ee2b541fd8e23189e06cc26b80c11caa0b6c3e88acd1d8a00ac4cc8e3304ea09c413682690b5e03d450a8b41027a3a5462782db0bba0c2c68e8d191242002c3488dd70d3e28544cc8b411a461d4447187cf1bee1a8427586ab106e12941658ac909ae174c4258e01063e15bc03189e503560dfc2c3413d8bde1c7c23489e503561064327847281eb2b243798693159503c624a841c80e313845718a5714a9018e4ae8ac90a9e1c7c37e87e50851017e0908ac708ee2b540168ac909ae0304566802b133209c4136838b116a22cc565805f1caa3a541b58e33158e11dc56a83fb1c4600b462782db0bba0c2c3e88d1d159206cc68c892100161a446eb869f1596191c47187cf024237ac6fb86a109d61aac41b84c909ae0304762802b04ea09b416680630eae2b1c6eb802d189e0b6c2ee830b0fa2347456481b31a32248461c8cc119aa2b3456582010c8e238c3e7800b0d221a7c23b87b91caa3b142a6802b13320dac7198e9504e209b450a8b411d4a0bdc3518eef146228ec3cc833b13d206ac37282190b0a119422987930ba6097a031c4b7108e047c4a4806b0d9625744aa806300ba17bc14e871f09c2119c038406387162b541fd8e231caa2b3418a81eb08b2126c07986e7027a0c7a02fc5af121e0dc416485d50b4617bc14e895d12aa1c7c2708ae308ce295c18a834303e6106402f86e70ca2018c4b180f50f5203c4528806b027b13dc37b4121959a09d426d83230d262b2a00fc0ad003d0306015899911a213fc1c28ace8093136c1918692805b00ac4cc80e501c215bc01688d1070a2b3a016c02b0092285407480d3158e11dc56a8271005a047441c80b9116d01260158271091620e408e80e901a62b1c072802b01c215bc23b8ad510be26641b5827104da2b3c3a788550f8a) (ReplayFast.packedGroup 6 0x2b3402d82b103d513865648c4f0f720d8a26fc3b30d8d13164d287a10741100e56482b70fe9031618180c507a50ff636f83fd0806226a259cad10dda1ff214ecacd05620a72257c44f0f9507ce18f89a483432b340f984590342013c22e44a7908e0c8c4bb834e894b246402f44a39bae1ecc24f87bf1be6141c47f8ddf135a1a6207ec0fd11fa33544a042618d1e0982232c3b9089e1a443e58464827b04f456a42f3932e0bca09cc139159505c653b8170893f383448a44959c1a250a249ce0d0d510c6618c895e806320ec018448b907637e223bc7cf006111ce6a188e288d3350c4cd44678a7e346a230c53f1a39002e29f800a86170c2c68d444f861634721dcc30b00150e863d885e886f30de41dc42db86f2177207ec2db077101b6035806c802b005407e42f787420bda216c3a10859010e3f0804286e70dcc566413b8ada04ea0abc15715a5007e455801e80c710d403142b5856a1182192c3250cbd019e4688066812310f4048401d85ea0072176c19305d911166eb8444804f25f401344118a7e0c342088d4d11be113c4e542eb88ae0baa130c69104c111964e588de84c3098446f444f9a3a1f2a222c4450d3e33043eb830b1a1a346c18687ca888b33043eb830b00161a446868d1a88770b6c2ee443788fa1e12208c00b1a3a1a42099c993082101e609980788853270414887bf0a0e0caa01dcacf0c3200ea212c8cd159910766f58df30725028e05182c4883718dc2718336883306ec32144178fee0ce21b4c4d906d11026009893a8803211c194894c87ff0ba407743f589aa1a4a1f8ce33061105e656582e7099205e20b4c9090faa1d240b44397959e1fdc401434f869e21ba1c9c67b13810e2e56480d30816140a148c9c112be248c3344255888a0a4441f406d88e2023c0368311159e145456341c184aa0702119c6210c9a1ccc1194377959a07d421d81f286e7016c25843718aca0d721abc5b506e50d464a78b7d10d10d0e14c856e81ef0ca407b415b98ca318c3ce815b11dd0bb60d788c4854726644da429d959a016c3ff420d902a1b8a043cea50d86083203fc08700fe0f2a14bcad500220ba42a9426d807e132421a8329026d09863e589ca84a30e4c5664243865225d211ac04916860562118c2a313a5084e42383290a0907561948296806f00dc02281d483df08d456841c795a202b40388244827f0e4c566411986ae2b2a07ac437074d011e4c9804681230a242ac84cd0b0100c635086a5124637da006c00d189e0b6c44887e903dd00360068c5105b622443f481ee801b003461d837911221fa40f7400d86862b44186829d11fe21f4568821f1a9a266c5698acf0f8a34345928acb159a0c343f482b7053a345c1bc82131872003410f8acd1a1a345c15b805b09b608c2006c00d00620154423823103ea28540fe82430d2a174c4c5897d089621bc0e3883101ea2b543738608801b09844578acb15a22b34186829d0a5a0944006811900ba013c16282ed04da1344048411992fa2b2c568821f164a2b3c5668d4d133634341868d1704260a742968251056e2b4c3e2823103ea28540fe81ff0dbe090c34a85d30122211c08c8873131619640e3845d027d0d0e18681ee827f03d456a4091942a2b44592800d1596136409f898b080a16cc2ab8090827f0bc4469813f0cb10c7e1bc8396863b13242e44117822e0522176c327065a0982156c4c9097109b626484b881771f3c3538df709d62062006c0bb04da0c340f787e905b6313c1bc8c3915962b34018800d081d0a765688d23043e34346a6870684db121c130c6ed15a1092666e88f8847f0b9c36f4231862a35344cd821395a2348c1188212845f05945684219939618c46a642139a6e2032096c12d0c3507be323899b15a2087c6a641cd8a223bba0dcc99115a106ce563803f087e189405041979326232a0c3c32d0fd505de530899308210076011801d0639055e10f840882830fc41f582df0b162b4209ece331c46389c71e8213073a0c241de88150d8a139a09dc0e907fe2b3a090c96f158d03de2b687ae81d716f407540f392b22282075c377080101de0cb853080e301dc04383ec80df113c1f9890080572b44013c02715962b3413a8048804f335429f800b159a2b2c1008cc10fae337447c8d1d0d22009c0698c3906f21fa468c892101d201c413088e3074a0dac563847715aa0fec7118e55005638cc74a827504e209b41348deb1bae1f3c6fb86a109d61aac41b806f1d8a03ac3e689450e5e2124700831e81d7264c0dc88d1070a2b3a037cacb0dce01ba06bcacb03fa00f42c64071804e03a40698ac708ee2b545658acd005620c41b5826d04d215041c3865902760fd437383f90bfe0b1401e858c805b06440164027959a2b2c01380df159200ac418836b04e209b4134842508422404079802b1062009c212836b0842240406f8ac7159203ac076882b132609c413682690ade035c52f889f00e21ab2079c22f15aa1b9c03740d795962b3456a86e700df2b2c264858d018200f422e402784d209b413882751d2a0dac719802b159a33540378ac718722b2c1008cc10fae337447c8c4f05b61fa468c86470a7e3474490800b0d22375c34f88e30f9e03cc06b8eef069a2b541fd8ac91c461ee472a854d004e0bdc7528ec511c1035e1a68ad507f6388c6eb8ac90f72)) (q (ReplayFast.packedGroup 6 0x40c42b886315aa132456885ff08ba000c3b9804d14760ca44a24165860e0ba417386970f8e000c0df85d315922b440b2854112d602d4278824482cb2b442a0896b016a22f412284f5080903e604d81b5055e017422c8a150a2607d40d5800715aa0f141e482e901f2184c306876b0e0a277434b82c7000608ec2ff8ad081f306d4157805d08b2134426c81f509921f140b2855705de03e40584165855e017422c8a150a2607d40d587c50c2a13243fb8165067e1c444ee413593261f14264805d055e07d40d5847108b2285428989dd02ca1f14238862114c104560da83dd0cca1b5c3fb8165022a16940ca8673066e133c386870881f3099407c828f0c8a0f6c4aa81bd0ce6082c35d833709c61b0204dc7c5013611c4157805d08b2285428981f5035613244c989dd0395026e157805d03ea06ac28980a70886159c56a809108b2134426c8a150962001c3e282050b12081c309860d0ed2243c4c9809b05de0a0c15787c500ba27740818863005608bc140409b860e0ba434b87c706ae174c1618ac9013604d2103cad50b12024426483dd049e199417f87f7022a0a0c2d282ef037a082c1e587c7067e13ea102c4c908862b5404882af00ba074a0e5c61502cb19945ae87f7022a16940de8478816304640584103855e2794568825f0bfe1db2053c9970c45001e3e280a7036a08140e5836108e2001c0fe81f9047613da003c05d055e029c0da81650f8a0d84306861308e20814264845909b2134408182af00ba07d40d584b108b228543e283610c1a11c426481b515aa001c1e182e9040d040e08183c906ea1b7410642058cc611d411582048397029c3e2836108e218340e5805d055e029c0da81650f8a0d84306847109922b5437381f5096211640d58a1509b2134400383c305d2081a0e5c3c90b12167c11581b50586004c0e58000841b19940da870500ba07d42588459035628543e381bd04560454161890f0c821c6c48f8134840f081411582a6800f06d41b0860d0e0a184c2c485250b3e0bbc332822b0dba001c08a82c3121e1f1c41581bd069e279432082bb0e3d0596157846f15a102a61b0859f0c1a08ac2d740a78152081c4cc84430fe2198c1c288d1055e017456885ff15aa1f141b0820508e2199436b86d108ea236c22e82c9015a078c3ae845502ca029a103c0a908861f1402e8489090e0d8423881650cd6089c15e855115a10596015883902c9029e33580a70579074e56a83c907ee0fcc37381f508b217dc14180d7119e08ea0b2c683159102a602e82af0152017422181d30886159c1c884430ace101400085670f8a1fc411b8993040a1b743e2820500be1b5c309860d0586258c1ab8ac9058e1f1c4fa81ab11a22b440b285f28153198c56885ff0f8a081436b88b5121e22d445987c50fe2110c56a820500be199436b84710da21bfc4b1847508ba236c56482c903c602a42a582bd0eba18aa102ca610671074e4568ad082071f1408183070b1219320b1cc5101fa343468b8d2b159e2b241038a0902c6095a0a9cac90152054c27641c9959e29b41b081d30c95071e44f8a54831b11f44ce418991fe21f447a41819a5613ba0a6ce3b0d5e393441b8853041904d6415834e825735345668acb04020c344d6873509dd040e1e687d3078e2b1c23884410f8a1912078c2df12fa25dc319858e8107020c1bd40ed8f8a03c204ac31f134a24246f5897b02b60cf2034cad1043e2b2409a82ab08ae071a007c00f0dda060a023cdd71a462b2c6608201065610a417b80259bc216f2000cad10e062b54012842f0652210c0c6818108ea17d438d80470a8200941c68843159a20ac0098001044228cc034874f159d01a646087b50ef61f645698ac705261f84076842104c62b2424486ff034618d41b4897d025619941bb8525040a2b3c1a783070b25011e3818ad5004a20ac2178329108606340c084750bea1c6c0c482a7159a004c0008047012a2b3c03485c3158e03bc5654069829a2b244be810300d20722081cacf14c22b541c68061159e10bc1948acb01de13245638233009a030408141c985260d3c437805d08de013c4d584bd0e4a2b2c0d5834903920dda0a6c14d0c0d040e22e8306812b0004566818d030211d438d870315aa0094415842f0026210c2fa8329008e0e34154821f0db62b244be802b112e0ca436d8ac900d22b3c530829306520d3c437805d115a013c36e8767058e1c945638613046501a63928720809f2b3c53086bf0b3e1d6c16340478a820e3456982a9043e1b6c1d1827f1592003c24486ff03460a4c4be8635025619942c48acf069e23542cf4025959a004c0008181031a11d44218ad1004a2b4c10f8501128a25f4564809d107100960c6818108ea210c4a282df15a22b340c48069159220142a080b506660a9c17480010e06202456a8387143e02541fb8acf008e013c36582df065a13cc01283490e49013e25986ed1352019c4d8830508ba0974001804f0f06100c081825a83af10bc30340bf871223b205ec0bf017a075a285c6cb085e253215ac545056908ce56387c50465141e2f185070925127e3d9849f0a0f248c6f94503864a0af2020cac9016a01020aacac902aa17ea27dc99914450de61bc88fd19aa0c7a277cd0d08d2348c4d244e78f9209e20e9c29303a5137e17489b483d70f0434d84de80b7) (q (ReplayFast.packedGroup 6 0x2665648007055e0174066809908ae039c07180ab06a102660668847159213243e280070c320134157805d0132001c06681b712b20b7c4a582fd029d026607d81f90132028207dc00701f502ae2b2810e813302ac07f8099028d03ee26487c50c32013453684e6819b2b240038959055e01740cc8351019a039c07185650ade0d72066c0070a0902660af8a1c809b00fc4838120800f2b5400387cd070e198a003cad5000e10bc0268ad080fb211c1fa404d800e2b5421f8c39087a10e46eb807d0dce07fc0fe844104020abc3e2805d09ca013404c8847036e03ec0f084d909b612ac6f58ec50666210c45a8475059a03341d884430c7a27f4139866b0166041c12640fb800e110456a807d0dce10e421e84e5013206dc02680131dde0abc02e846f1d4a33540058201087e30e416d8cdd11f211843488dd71caa0fec7118e950a9a29841d586631c6611d43e582f30d3e1e8c6a68ec5139611dc27586ab106e1b0c3438ebd1d5a20544298e4d01f638ea083c2e1057903ee07d80bd90c2026e7008deb0ca9026618b894905be1a0c04c404d80fa2b540038439087a1394157805d08de2cac6eb86e703f607fc0fc84410f8a026c0db8993020e078426d85f71bd60b5c199884310b622d423a80bd14c21b5c372875f06721cac29183b702de099402680730f161b7c4e3878f000a26d42ba8812820f211c349409b855e252416f83690135040e083811680fb0174157807d03ea06ac22c81750402001c56a843f187210bc21e84391bae110425884d11bd63b1406640fb9096213c4a440cd8666335400582db19ba23e423086911caa2b541fd8e23055e01740098a61075622d477780731c6623445688d230f9617fc3fc869f0136212c4878e010afe1a9c66087a309d60c7c6a686ab135a272c69588fb11e21ecc6ef8e3b1be639344e0885307e207aa03ecdd7055e017425881f508b2144c6f581ab142a13642688e9500f902f650a84d909a23a5403ec54d1d4a001c56a843f187210f421c842f0882080453083ab1c6601f47778ad1066622d466a82db19ba23e42308e5515aa0fec711800b055e01742ff81770ff2026c425890f1d8a38042bf8cc10f460c7c6a6829a80fb0ccc03e88570f31026e23d8949159202d42f6812708ba0584177407d9292251c431879880ef06ec1ed4075881e244a039c9930709013656880ad123201d4066400993423b142d3400795aa00243738007037606c43e28a61009a1a0423a86d700ae0b9c485806480af0c1c188404d800e06c456a800914c206ec4c9804d00e628540f0807705d20b9c34b86df059e01943e386d70c72015c374407795aa1b9c15783cd060e13e402f88d5000a108a039c00715aa002437381b1002629840dd807305ce1b7c16780650dae11d419a85c7099e0cdc379869280e7004c1e684f70b95015e15f8334809b004c18e4009800e06ec48381b115aa0abc02e84c903ea00243318a6108ea0b3436b80bd09ce0e5c2388065079601dc1e14009801211c42648007120e1f143fb861480130abc02e8459142a144c0fa81ab0992001c0dd89070f8a29844c989dd017a1fdc1cb804d009e1dcc27b885710c628ec1b88944800f015c0da800708e200243e28663062211d202bc00708e21f14221805701361624310866500e604541ed407388e20abc02e807280af1f1400382af00ba116450a84c903ea06ac2898471132627740e540078012001c56a87c514c2015c0fe81f90dce026c46d81e301f606d407c8ad1056606d41e582e914c20994340899308ea08ac4da871f00f903ee2218919055e01744c9829515a202b4122875d04e219aa02bc00914c2001c1328ad5055e1f1402e8057036a144c22c81f5142a06ac34088b508ea1124166822b14a2132456882b30bfe01344ee807707960ba44da871f00fa000c12f405780120abc02e844308b2285453085130d0207d40d5800715aa264c05389dd070a11d456882c90ba217542ff87831592019c05a875d04e207a419382e503c6015c4c340f9870a293c45a86cc80fb2b541e582e7055e017446d896b059e02b407c86fd019a19042e980fb02a501de1fb845d01621b440b9818b00ee14aa026c3c50476000c395806480130dac003826515aa1f14026809b0b12040c0da800908e20f74332807c8013040c0da8ad5009a026c2c486e703f207f4264800704ca1f1446d83cb12320ba407c81110c1a1da4004407d822a19141ed8955037a19cc1058479066e00142ed86df058201f435d411582360f4a004c705001226d2088c0f90f8a0f741ed866502221134066410395aa013404d858909920abc3e2805d088604542388073020504562218ad5009a026c37381f903fa132400387c511b60f2c48c82e901f2040c3b4811480e706f433984791592001436f807300fa17b40158148822b1624373891901f2099400489b51325002616786fd0ba62b24055850902ba190445180090e3d040e1ee83db0cca1f0a07cc6730bae02ac564409b95aa1b9c0038265055e1f1402e83c9079a0c3c23882e70c8a0f6c36f8955037a19cc105815f00e62b242f681490d7600ac360844309c606d419b404d826a026c0da82af00ba116450a851303ea06ac264800715aa1f1407c8589022a184c30687690e0a059450a81ab036a1c144ee8ad50b120abc3e2805d075e) (ReplayFast.packedGroup 6 0x1fe43ce8e3b0b6202a424a415192262b2a0a7c77506f10526565804f15a22b1c111822515921b3c2b78074828f2b5471183fb0775051668683a0826f04dc36f410d899a0a2a057ccd518762b1c18f88dd134a1e742af8666813b26943ce83628117343446e404f8116174c5658ac71592013c02e86cf15a20adc2ff809d019e051405784fd05be102c13680cf0736074408685b305b902762b7891303ca103a045c04f011617545a7809d15962b442a084890e061d34563803f026a0b0c36b83e3158e26645368106813b013c045809d159504e674a8ea502da20dc6ff8e010e760e041aa4107899200fc44f80630de60f841a482e90d2e041a09ac4c914da0b2c308865b081e02dc34984e7026307844f0409d913e244c379408b959601745688ac7114a0b7c56480b50a821c5c367809d073220a40cf809b056e013c01f84c90262121c2b7816b01160a340aa82c508e2001446281c90e9d04c6202889f128903ee19180fa809f013c56a8ac715a2174c5648acb02420a6448981e5081d048e41784a6809f013c565409398760c7c56389a502d1013e56a8ac715a204c45688ad5158e1324145803f087e01742ea8b4f01d6046c1c38a610e9e04d43798a3b08ea0b3436b8983081e01b4059804f09ee12b41e18093047e1472027c541070e0264563843f0b9608dc08884d109b20cec29182ef15c2187409481510246013a09ac9930e9e2b541c38099099200fc21f84b510020f8439084f705d2024c34b86df0f920df40d587c7072d04c656482990d9e15bc489840f034620a208ac74f09920d241a5813705d20452093c4c9007e03bc194826d05d20d7c08ac69712f2041e16382cf0dbe0e5a075c02b0da902ee29a85208153242407540a3813200b204dc2eb1591021614c840e80b7016c05140778522389a02bc05d035607d2028cd23020d012e2578465139602ea016c7c5000e1d3c3dd805100ba012c0da874f06a22b543e284e90f760e0c2178ad10dea0ca43318a61126a11d4115856d014a2b2c016872506221afc2ff847100ca1c3c4974051800e012c3e2874f0f7606d42748ad1072a150435e80690ba601444958475147608b43db81390e4d01463a780070f8a13a4568821f009615a437a87bb00ba06d41ca85410d7a01a4013828106520144356876700ee287409a859a80a315a41408a61072a1d3c56a842f0856000456584c906e21e0414484f7080e074c165806d0585012e02e80510e9e001c3e284e90f7606d4025826f04ea09ac1398cd506a2388c56a8eef1caa2b4474a8663032e05dc3e684751c6608ac11683fb010a3b145658cc1061a035c100866b0bfe117402b800b0fae113c3488dd70f961a7c4c9854d1d4a2174425885710c227747008deb0d4e13ac35588370d861a1c75e8ead102a214c7268e3b017a045c4a08c510ba6013a02bc9490882015c17282e70c2a27ec08a408585be25f42cb404b80a21f14003874f00ba0d4456a84e915a21bd402582df12fa100c5648597026209c4134866300e61f340b880d6809701443a787c515a21bd41a88ad5000e1eec0da805d010a049c1fd8e331bd63b1466a800b1c4613a47778e551bae264c74a866314c211d4115822d1596330418682010bfe1f5c22787cb1a1a1854054872b0d221a7c68b809b00ba217442b8927126e27743e3804b037a06ec2e980b50c82018c2d9838a8137252432e8c39063e033423b88fb09d61aac41b873b10a6393471d87b30136380445f89dd109a013a09ac1bd0cde073c20d862e824f264c2f3408580922b2a028c051069901de17e890e80a32b44009874f000e1f14028821f09d1014602885d315920adc001800715aa04d40da805d159617fc22e85d3159202d42a08ad5070e049c0dd81bd0f8a0174274802b0fbe19ac03b864108e2183422081e30866220c2d7405180a204d40da87c508ea28ec115822d0d7e1eda028cacb028e04d41b58a6109922b541c380070f8a017427485c30bfe014442b885b080a0214015848709120b2c33582bc80a3251439c82df00a1051e09a81b500ba285426e82a10b96051c565869303f207f42078ad5070e11d427b806d0475051e42e8867128904d6003874f0f8a1eea090c6cf068502164cc8843121e0ec4115808482371d3c35e40858e560632028cac9016a0aa42cb808504d2014208bc9ad0199001e003874e810f38cc2a68d0d1d2a388c27789a51bbe038c3c48e3b07e21a2c043411595a20af40d1824703e902f642580bc81372144436809a819b348c69580cd08e504460bb8520821f377c07140f59c86391407a8413081a0822083c9ad0301040e4d685ba815734ac0554077837a01da07fc2e913fe1a5c21340fb89b616e2055c9a5015503b6565827901cf00fc2d2408790a61a6c40a80868157388c2778ddf01c61e2405540e38916127a06cc85f1459033668689a481572b54711817e814b0ca421786da813311f42e74007959602640038351103902660038099014a1a0c4ac86730c0603b421a81b1110a0bf40a740a58132001c4ac80cd0c320abc3e2805d020604840d883370bb60afc19a409989921f140038619009a256402e80990ce61a0c076860315a206c41a880e3108e039c37780ab01660364112862b014a046c38940e78362221417e814e81c725644a882fd029d03360de81bb01d9)))) (q (q (ReplayFast.packedGroup 6 0x67c14987f70271020616e88470b661c841a58ec5015e25cc0408d0d19aa198404a409f819e05ac20781050691007e264800715921b3c4c9874f14c20374568817707d202d415b80130242013404f8299003e08dc20280170346088c09481450471046602e871d0225028e36780a30d6d03ee1e8812881c7314466a8940815b017423740a383ca007a04fc4c7051502160f28084803b00744fb404d8146023a014cd0d0e0d007e14c843f081e047c15e400798720b6c563804d19aa33740a7844f0e9e0d4456a83fb1c461f142748007055e3bbc00f8deb1a9a38cc5658cc10822080418f89ad1242272c5688d2300a200c402384eb1c761aac7268e950a9a01cc3318993073a3b146eb8ddf015a37ac6a68cd5063e0b6c66e814f040201446eb8ddf1be61f3456a83fb1c66388c22789ad1242272c01884eb0d56011c71d8e4d1d2a0e74568874f02ee1534691802909921f3422b8329085e24fc49a84150a66287c225871d0b22027a014ce5510a6047440a8ea50d8e1cbc014869b1a1a01843ce887d0612314418c40ad9592313c4c787b900c21e241958309077a205436386c50d360b4c3438e550ce23af4495897b1d5a1c9c4778ea503520dfa04fc1130589022e2648053825604a41d483af0eee1172026cac7009a2b544ac8619159613245368013113e084c14b84b6809b0fec61c82db19aa33740a7844f15960804660831f135a24841dc86911a9a272c1d28dd708ee007c6f584c91c663a542a6804d1c4613ac3558d2300a2377c0238df31c7639341ce8ec5013e3a9436180531caa214c40a8ead1d7a16dc16a83131342169c75c8ea91d321a6c184877d1a1a2692029c3fb18720b6c66a8cdd029e113c100831f135a24841dc869113960e9423b8e2309d61aac6f58051008e38ec726839d0992027c75286c31d8a377c5688d23158e014c5648c4f131e1ee43c4832b06120ef440a8ead1d7a16dc16a83131342169c75c8ea91d320b4c338897b003202a412b808a80a71324029404d9596132456387c5143a1864536804d15a2084c3a7834d04f210bc373834901f60efc05684a50bad014e2b283290c5a0dc424381d6803f30e416d83b919aa33740a7844f0d22136c56387c51a9a38cc5658cc104020c7c4d6892113960e940a48eef0e9e13a41a882af15aa388c02983fb1d8a2b446918051027e00c422e84eb0d563a542a6866302ee1f3416c801f1022395447a8ac9189e20dc3dc832b1bc2038c71d8dd71c9a04620a4c2351595051615e856f030a060a08cce951c66214c40a86c70d8a1a6c34383091d7a270475685bd1d4a0cac1808c4e80e302b40388716818f31943598c6281632b2c37381190162076c22e80c7049504e63298240823b00c402384eb029903b608e82bc815f37ac6f98d231bae1e244e0815b0289024e66a8deb012625ec0108deb12f602bc00d866081cf02b41fc87fa80f32b5456584c908ba04a405b80b5015a0b1446d800505ce11c4127858501ce03b4250834705be01e2094c129132904de3f981128257112c43a82df139d04563ae872e81f72b2c09b827881f302a412b40dd8f9a17f205ec89b05fd02ae6f08df30725008e69c82ed1a6d0086011802111e902a60c8819313a1006e0d681af13a1006600c801b11e9023e56580490019011e6eb810e801b01745688ac7008e026c2ea85d3001a29843a780f9011e16b4563809b127e28543a78a61146e227c0938ad4811f29843a78680808f2b2c024800d0152198c055805d158e298456880470f9a174c2ea8475059a1b5c56a808f142a3b1461d82db19aa33740a784af0e9e1af44c98e2304023bbc660831f022e10fc01f84450ba639546eb847709d600cc08780bd02560454044840e811f2b5421f851d0d2607f40fc86e7081e023c46d83cb059e0192055cac7001a011c3a780a915923b1461d82db19aa33740a784af0772113c3488201041e045c1d2878d18a21af472a8e23040230ec66082f7006213ac6eb8ad51c463bbc087803281530034023874f15a205dc530805d0352135402785d503e21a043e688ab08ea0b3456a86e709aa172c349840f016612641f5404f80ba14a456440478e9e264c152400d801a03ea019ce951c660fec501400d80ba013c0a48ad10ba6175466a8099001a08945638047039a15bc06e8e551596388c61d82db009e2b44686830b043e353466a8cdd029e09843e582191bae11dc2758e950132345c6f58ec5040200cc6604047844a088c2078913159500ce2a68ea518760c7c69180aa801b37ac5368c3b05b63434185821f1a9a33740a782610f96086411182251d8a08845638dd7081e11dc47d81511332073427a856f01ba1b3c0198e55189e2b2c660800d04021a4c26482551bbe02a42658c3b05b634341858cdd029e1f2c10c8dd711f6087c6a6826108ee0894111840f14da0884563820104aa04e40d282cf0c2e157c0e484e71982003410b81f91372377c02380a10b7a141c0a941398402132c09c40a98272141c6f9880b059e185c2af8397057207242d881f9042e02a40508153892a111c32441398dfa1364268870318760b6c686830b19ba053c3e5821911f6087c6a6826108ee29b42a68ac7198200344c18ddf0a0e37cc09c889507be004436b84de82733a547528e33139a05b43558dff1c02208447781391102) (q (ReplayFast.packedGroup 6 0x2e05a82b108ba05c40cf826703b20902002c00704e609bc1358acb0992030406b805115a2159c530874f04ea0d4456a8005000e09cc137826b1596132406080d70ada159c3a7835115aa117433188b50f9a01cc711899312d233043eb820100a2298456881331bae395477782750aba158c74a8e330f8a1ee466a830d001612bc34f800d0f8a001c139826f04d62b2c26480c101ae159c3a7835115aa117433187cd00e62984568813304ea15742b180b5009622dc03381710cb2068c228804f081e0af425c82f1026225ac17f859e801b313c4a0811708ee13ac3558837001a035c56a8acb07a610fc01f86650c2a11c4097808311b5003661c82f700c23a9440f84d50352034449489d513b211bc2d4837f016e040402e800d05f212740a0879506a61e8c250806f014e243c33b4005958e02241e98303087e00fc33281b30c4a0f540cd8179108e103c01c864b024a068c00288d512fa0eb2030c54d0d86388c72a8e33021e38ec7268853102a3ab475e8ec50d0d014656480070ace29843a78ad1026609d4139826b1596132402588b703460d4456a805115922b4405a80070ace29843a7813304e609ac56584c904de0d4456a80b10cc61f341f684510cb222dc0d18717037209d402580d70aba158c027840f057a0bc416288b103ce1eaa028cac7007e0f62027c7c514c21d3c2a8847100be1dbc12c80bc809701543354037913e1ab200fc007055202b4016401989b20ad2006cacb058a1b7c01b851c800f0064565804b000e007c006897d01320fd4039884713b22754437401f80922b2a003c04b15960064568874f000e2b2405a84c90d9e0144564804b1596006403e800715a20fa405a82b7132629842a384d50e9e037400f8073009e275409486e70341014656a86b7086e0c9c259404b8096395466087d71596080400c8ad10e9e001c6a68e3300263bbc35b86631a462b5471187cd07f6018c186844f08ca1f2c66a89cb1bae018423b872f1d8a13ac62786ab128201446ef810f1c76393442983c100e22b2c01f843f0992151c26a80e70646066c10a835b08c501c66f58df31d2a2054363869b06121df468689a480c7012c3a780130d6e2b541fd80190cc61f347118d231dde395466087d71596080456881a90a8e13540038d4d1c662b2462883e901c61e4407e80511a1a113c23287cb134a272c018804709d638ec3558e4d10a60f0403189091bc21074184869b07663b143634063856e21f41eb89f680972b2c00c84d5009616b2006c01915a200342e180ac8097001c0258ad508620e0c5658a61003213545688013166a01cc4e480ef099200fc15682e909320a8c3fb81f90dce2364050404b9596001c1ff899314c200643a781c713920c6c26589c30d6d00a6016808e8033021c6f58dd719821f5c186844f00c62b541fd8e230a9a11147528ad11a9a38cc0388e551d2a01fc762801900fe29843a7899300c62b5406e8acb0992001c014806315aa0fec7198e23000e11146eb8d4d19821f5c3a78081061a113c56589931a1a1f2c4e5847709d61aac043807f009a3b140388e9512fa2b440308e550dd6135c6f5854d04023a9442386f3129228ec66a8d23010a313c4a08051134a011c6ef8789027a024c38f86570a1a06ac2294029896a1a4c26184d901290066777804b1a461f2c00c8021139627dc014811c80ff01c474a808115a2018472a874f010e37ac6eb8cc10fae0c342278a611326018c56a80dd0266001c21f83fb1c461534565803f099208042228ea51a9a38cc0098eef14a21f2c4e5847711f6335427586ab106e1b0c762811d0d0e014475e89411d5a313c40a80671362214c7268e3b0f6637fc70080a90f7e23d435c81a500ca01fa038c06315aa001c565899314c203bc17486970652021c6f58dd719821f5c3a78081061a113c06e843f07f6388c2648201088a2b446a68e330136021c040897d15a201840318ad5000e2b2c4c98a6101de0ba434b803f06520d7c136874f01ba04cc2648013083e2944331893f00e21b7c1cb87f7110e26d44df85a081371c8436c8c4f1d8a0d742d684c309b233544a089ad1242272c23b88fb09d61aac04a8eef0cc6348c028893f0946377c0938e3b1be602a4254409595aa10fc565803f13061d3c08684f705de0f24187847109cd021e530874f1326018c56a80dd15a204cc003843f159600fc26484db0646039c0cd81370e25018e043874f14c2264c0e38ad10266001c565803f0992020435b889f00c225f4009804d0de6018c390834b0e3225cc17481071116112c4388405138a12244da81350dae243a043c74f159608d435b400b80161a446868466801f122400740818a9a314421d83b9198203f4227869115960804568800707d22b24752874f1a9a38cc0718177135a24844e583a50102314421d8cc101fa113c56582010e9e038c4d6892107721a446a689cb074a2b440bb899314c2001c1f48deb159238cc1fd80dd1d2a028c7118dd708ee13ac355801f1dde198c69180511a56011c71d8e4d073a021c56482b70136035420a8935127e0462043ce55010d020656a8e210d6e227c691805103ca004c0268031008e13ac71d86b11bae1b3c264803f0486377c1cc8e55069a0ccc61d86cb1d2a20dc0408acb007e132456480b5056e0b7c07883e7013e25fc314873d0dbe) (ReplayFast.packedGroup 6 0x9e762802681373b1433f402b89d600aa04cc5e30d55025624986aa8127178c357408f8522125200bc2911c51003e00b800e807b0e9401e408d9396098401e408b95a6159c114839e810f348c56889f7058a02744844085914e1d52025c0e50095020e08a8ad0810305f41984079959a335403c407f91fe23c201cc85307823b1474a803880df01bc569407d9c660fec3a1406199aa2b345638ac90f72018203cc20103e501d6719814680e72b4c41c82b104ed01c671983fb05c501be0028acc80db148c05d40698cea177a033c3fb0ee1018e56988390909018661c8c4f00b6131202fccd5137100a6185802880b730e42708ac680b337ac4e588fb008e1ecc47880230f7d01460558e2680733a6401c8051004e0d1428b801e80ab0e0c2b680a480a7375c19e40518a9a00d2020c00b00822b42027c4c1137900ee01d8378809b3af42df404195a6087c2a4403b8f420922001c0f5000600ea019ce99006500f66eb84768077390c72283a708261034101403987663aba01ac8150d8900ce40a8eae805f38f4727402b9c761ac2014c3b90d21009e77786c8803f3bbc293401b81c2016a00cc0391595005627586ae8027260443b400b800a046a003ccd511ba0cac69b8d39004625ec3c389d0800b004c0038acb000a002c23e874f14c211fc24084d5133211ac29e86fb15aa1f3445a8ad10f4e22b400a86e700ba25f44cc8a610e9e14f45288499123627544ec814110de1e8c2bf890e802b0aa40d480590d3a1cfa009cacb1592004c56a80050016125c24d8499000e11fc158874f14c213544cc80dd15a21cbc3c886590eba0fe402a81f680270014005847d0e9e0d42005c00b15aa1d3c0028007113e0d442048489090e144456882a9002615c4140876680271d3c0058ad514c6227c56387c5029618644ac8a1d101e07142b58211058e1b743b7400b80262b2c002800700160a1c568808907a6031404b818b081e063c247848d02162002005c01300161f34331400b87f62b2c660801315a2348c3eb8c3906f212bc00583b9089e1a44563802d0e9e0d447118eef04023a947198e9500e6198c53a8cd5063e045c4d683a51a5600546868dd7134a11dc27586ab00322b2c00a8048803337ac4be88fb0032112c00d897d1dde1d3c1a88e230cc6375c23b84eb1bd623ec00c844b15961324194842f0e4216446eb8deb11f625f43a783511c4611dc27581770cc629842a68e951dde0fec7528e33089621bc4128ec5003e24ac72a8033023a1ecc07c8a08803f2b1c3e2872708f61cb4163842f05a201e200dce5508f620dc762895d00c200cc50487b31a6e34e400d859c8033153474a8ac70f8a0fec7528e33127e249c7628e550e4e00cc08e87b31412008c4e8401599821f5c61c8379095e0ee4227869115960804003874f0026002c5638cd5063e045c1d28ad1004e05dc039854d1d2a0fec3dc83511c463bbc7528e330ada09ac1398e5501ae3b1408e82f7189e02d40b884510029002e0038ad119821f5c61c8379095e0ee42278691158e1d3c00983511c463bbc565820107f600144cc8dd70d3e3a54530807302ee03740058d0d1592115c72a854d18a21f5c1bc84af1a462b447528e331d8a335418f8117134a047417b80c702c50056565804b000e2b4415480b5000a1154264801904d609cc2ae80b100ce196402780ec8027001428884870912004c5658007002a15c436a8ad0802b001c5638029003e0014009800715962b1c0148ad109920aa43e285110a1e13fc27b874f002a004c024401592fa005416583e5016615440cf847100da023430a890f0cca00dc36882c508ba04b42e6875e802b004c5658ad1000e132415487c5000a298402685110912143c27b874f0ade103c335804b006a00bc390835f12e6005401d8615067211c437b823b0dce030c0f7819f038100a60038ad10f8a001428884870912143c27f84f715961d3c5648069107202d40dc8717069a132402582bd03da0b2c238805f0c2a1994368896b08ba03c4096875e803f25f401540158dba1fdc2c281df08a500364388b6d10e900162a68cc10fae0ee40038acb0402001474a8e33080a00343a78391099208dc4be802b15a20aa40bb8d0d06161a4400a8eef00e6198c1a887cd15aa388c1fd801f000a001c10e821b073d007e0758281158e30e414182890f72007c1bc8dd710de1f2c68b8cd51062276434f831f1d4a0334762835d0b96395426884d9023a0bbc1b382f6802b0014003839112fa00ac3a781770552135c264823713262984202804d043e21bc0758281104a2b1c14282930906044400a80b50372022a00ac5ef01320dc439c894914761c7c4f381ab02f60322006c0051596001c5648ad1001a034c36a821d043601d2006c007000a2b2c5688391099208dc5648019016a1d3c0bb899314c2101456387c5001a2b1c003800515962b441c884c9046e2b2405a874f02ee1014026821f090604a42908167002a02d415880e904d214140588ad4802b183c118828505120fcc2fb85ca801b01cc331835114ea1f3456a800b05be0664015895d0096003400380050722132411b8405043a086c3ae85f9002a00a407d400d8e5e22dc0dc87170c1e00a40d5805306420a24094812b13ba0ff422e859d007a105a005cacb09922b2405a82b107da002c06b82690081))) (q (ReplayFast.packedGroup 6 0x3a94002882f003a064c0ca80a90ba6147c0498dd71a46004c41b87650e5a1b0c4cf895d00ce27e442985e1001100460018489001e103c16584ad108e11f40028977105e21bc02e8acd05520c540d58080801f2b2c00e809100061224243821f000a25dc0068acf158e046c000817d0a1e0a7c0318ac911ee15e416186d7084a2b341da801b009e136417780168007087c002801d14ee25dc417854d1d2a00347118c3905b63434014830b159e2b1c5658cc1099202441bc82370f96288c4238329065a0c9c091886f1caa017425d8acd19aa22b415484d104021364016831f1d4a22ec08b8d4f053e09f402b803d013207f40e18003008e095c007801501160e3c41b8ac9189e01b436187b9136626e441a805100ce00aa006c005001a159c2c1400d959e007c0068ac7000a211c19480f2801b2b2c00680491599003656584c9159e29b40068005112a2b1c4ac8619105e25dc39084b7096a00444cc848709120ba441c83650d2e109c04a82930f8a14ec566400d959e007c565800d00922b32006cac7159e18644ac8ac915961324002889503aa1c840068a6d096e12d4008899901fd0036002882f0ba615ec006401d803a2b3c56a801f800a2264531845a803b159c5638acf15aa18640028acb12b222544bb8401014e1a4a00dc2930f8a055a003c8370d8601f40138853006e0c4a002cacb00462b3c566800515a615742b18ad1005e2b54003801b159a001c0118acf000a2b4c2b68ad10212395474a802f1c4638cc56a83fb18720b6c686830b19aa00ec3e58d4f139609846eb847712b620dc69187370992018400e401b959a0aa4128810908ba136c05a8373053a1804025845f017e182c1f7823d0035001e74a854d00462b3c566800515a615b472a802f1c4638cc56a83fb18720b6c686830b19aa00ec3e58d4f139609846eb847712b620dc5688d230e6e00e403e8853006a001c00f804b0061007e74a854d00462b3c566800515a615b472a802f1c4638cc56a83fb18720b6c686830b19aa00ec3e58d4f139609846eb847712b620dc5688d230e6e00e403e8853006a37ac1548201000e313c03084690eca009c189801f013e24440198ea5105a22b42d48e37008a07e4028899f0042021a00ec3230a9a3a541fd80071c6611a4087807d10a600d40138313003e027c48880331d4a20b42698e3709720094248801d121100c60138313003e027c01889108073272c03f40319d4a1f6c0414023959e01bc2a68e951a462b440178ad507f6388c61c82db1a1a0c2c56780071c662b3466a80050076353c3e5873713960124046895b004601540188e551d4a20dc3618027068a007c04f891110a61d0c02388f111fe010a011c02f1c4638cc56a83fb159e2b340028d4f18720b6c686830b19aa00ec3e58049011a256c6f589cb1a461cdc1008e9515a2001c02d806109de011c03e839d00722b340248deb000a353c003854d1d2a03dc75286c3004e0d1400f809f122201c40288909004623fc3df899f1bae1d9201cce550072375c41687651c6e267c03b80508087375c02c403195a22b4c15580b50f5e069c19683270eba2412017cacf000e298c563802f159a0014569803112b2227c1994037815e007a018c13b113e1a02017cacf000e2b245318ac7113e00dc340884510861d4a015cdeb1a9e0e8c4848e5500a2214c6eb8008802f2b3c27b80b301961bda004c97b0135001e5658acd159e0014569856700922b3c566800515a62b442b385010a9a3a546a78c3905b634341858cc106f209843e589cb1a461cdc565807908d200c46f5835919aa00ac04780170652395441b8ac7064e01cc56487b9189e028c03d807d10a600d448e884707f6080471980b71c46375c028800700be01d4034809d1d72013405080090689005e5678acd000a2b4c2b38ad119aa343461c8cc106f2348c39b8d4f159601e4234802b05b60c2c13087cb139600c46f58359011e0fec2a68e95158e08042648e33086e3a940178487091201cc1d18ac9189e39543dc80a3106e01ec361807d10a6244400b402f95962b3c566800515a6159c489401798720de439b807908d2247456387b91caa153474a8dd7000e005c71b882d0ec23ae402680a100120d12015cacf159a0014569856715a214045638ad512b200ac4238329064e010c44f402b9c662b3c56680051a9e30e416d8d0d061633041bc82610f96272c0188e21008e00ac569856715962b445638ad50c322564536854d1d2a348c10084c9086e02c47528487091201cc1d18ac9189e39543dc80a3106e01443618e37005e014c42980330ec23ae402680a100120d12039cad315a2087c0f28072816f256444f8042816702ac52388451289010e021897103ca2b22058cad5097e227c14b40af9222027a03fc04700fe0162055c0010ea5029e53682968133040c277408f9c660fec04785f10131029668680288147348c5658cc104020caa04ac4190efd006e17d82f500360af2047cdeb012a375c3b2407b9bd6247404740778312242202fce95158e2b243dc8c4f1a9e30e4019882d1c6e017c03b4025804a01da029ce33105a01ec7218e4512ce19c448b866100a501466f58050813701a44ed809f01360c4c0048eb91d2a1d82047cdd7011d005e6eb801680770b6c01d8acc81433af416a409f9d7a1d1204ece990cf9) (q (ReplayFast.packedGroup 4 0x88448780090f5a2b2a004c0d306822b22001cad10016000c2b680df04f61d9a001cd0d15a2003456580130082002456489930022003c711854d1d2a3954627843b014a348c0058d4f0616330407e87cb0e6e272c01e800280272b2c26482870082264c5308ea500260b2406d81870f360ba452886f913d628bc23a401380122b245688acb00220aa405687db035225f4264803f011210fc06c885f057a1d74423819d0bb2112c129879f05ce0062008c4c9007e0a1c044843f05520c8c0a1832500920564197880106be158c2ae82e506de0db4281875d0172025c12684e503b9000e1fd8e331bae000a007c89f08da1d54411400d80822984455845a8013034c158800b15a2022456587ad043610fc367840f0eba0b9438c4007913e240a001c95b0072001a000c005159e00042b389930bcd00060008993159e00142f340019596000411a8acc80032b440018489090e087c0028acf0002241408d400199822b3c5658011159a080466a8003001e12b41548113158e006c5098489003a0cb41c783291caa103c423854d1d2a003400482cb000a25dc5678a61023600040be80ab115613dc28082c30a1601ac36b83c50d7e0192004cdeb18720de456782db1a1a0c2c3e5831f022e2b1c56487b9189e10b41ac800d1c46011c014803d08fa) (ReplayFast.packedGroup 1 0x2b3c001800500022b4a002c0050235000e0018ad300162b32001cacd00062b4400583cf1595000e020800315aa227c56882a90016264c003808508da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804a008009000004050000400000000000810008020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804a008009000004050000400000000000810008020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804a008009000004050000400000000000810008020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 100, 107, 154, 172, 174, 182, 204, 207, 219, 229, 231, 234, 243, 250] 0x40804a008009000004050000400000000000810008020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j17.mp hpred)

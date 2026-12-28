import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae35469893)) (.fork (leaf 0xf61bc3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ba2744a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12689c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1298a2)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124898)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x202384688a1)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4f01e)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x1be33c4f88f)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x123896)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xecdd2254)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcbd9031e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdbdb024a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639471863)) (.fork (leaf 0x15a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1161fb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf45e1258)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x85)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63746d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xeadce252)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1121ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd95ab248)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc4f897)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd5da4246)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e821) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1151dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x10e18d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x12d82a)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e478881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb0d5a2b2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x10d1ab) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14585a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c124e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc1d833)) (.fork (leaf 0x1101b1) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd85a9248)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x13583a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12781e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x116a2b)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeddd4254)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc638a)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a859)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbdd742e6)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x87)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69897)) (.fork (leaf 0x1e61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1be35c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12a824)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12589a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10ea1b)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c8a8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758723e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd65a5348)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023846c8d1)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11518d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbfd782ee)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf7de825a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f470881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x109151) (leaf 0xc157b2f4)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdedb624c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10d1d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee39c5b8a7)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc037e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc1b833)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15629451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xf61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd45a1246)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb4561234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xed5d3254)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12222408809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121812)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c678c7)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe6dc6250)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d459893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f23c)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x1111b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69857)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd259d338)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xca58d240)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd9dac248)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2444688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1c62ac51883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12c828)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd5da4346)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x10f18d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf75e725a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a815) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd159b244)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea5cd252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f1ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x120890)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd8daa248)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb956b236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15629c51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a895)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12789e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd55a3246)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d5254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10e1dd)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c678cb)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544c859)) (.fork (leaf 0x10c175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2844e895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf5de4258)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 7 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x101147) (leaf 0x17a2b44e88d)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b9370)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x123816)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12a8a4)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcb58f240)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2d459833) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdb5af24a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf3de0258)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc758730c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394568a5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10f1ed)) (.fork (leaf 0x16e27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x124818)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1141a1) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12681c)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf85e925a)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c05082a0845308a416c42bd907e286a15dc5d10ba628a215cc947128625044a2815b0b960aae2e68a28855338144a48e06854b21cc43b815a854723c4202420998fe0824640426b903e09aa14fc81f11350a7650a8259085629740dd429b98663122091c12314210a6650a81bf14be06e214bc937156624ea14ace3502fe38da149cd9306de3652148ce051c0e253c4a8815a851b0c24233409981322842145cd6b1afd05f66e6817d1b9d09fe72b827e850f29f423442819432279438a427184e2398213fc2711cbd09de4a18941145109ce50a8429037109c672d81811cb906fe0df8a1484df044409c815a840731fc1018c8084db207c3418530828f051c0ab426b903a055a133c181093109962328a1c810b02142a48a1a84c728540bc842503590906159824084c301fc04089a51435097e4d2898c84b70db41b4815884b325940dcc1b91429095e00489df12c626f44ff42538fba2acc3f04251943a264c55e898e849f23cc47a8156849b163c507424b9176230c514424993c6091a122c85b0489091e45488a51451091642f815a8487164c5074241855a0552040c0810d25040e2a48545141e040c095c1290256056211fc48508c108e63bd8945121908c6230822f863a0c6c0aa414b943620fc0a58842845b11cc349422b86260c440aa41d98ff60762114c2ed05de0562113ce7d1d1906d60da8ce2844b06d46704223836a337a110c1b519b9087e0da8cda830f061c5fb421d830e2fd210dc18717e508660c38bf0842f061c5f7418b83162fa210ac18b17cd084e0c58be48423062c5f1420f83162f820c8c191179508360c88bc8841706445e3420783222f120ffc191178507f60058bba835706ac5b441fb83562d9a0fcc1ab16c907d60d58b628327064c5a4419983322ce20f9c199166d066e0cd8b2a831b066c5944189963606240c68b0c83e3062458441ef941a14220f4ca0909e9079e505828c83cb226c55b889e83b7204c0ecc8c1113107060b2853d101214c208fc11f142106de67a879919ed06d666b800119b106b60db8a14804f284408d80270241067603f8078807b0b5c01e82de832f2d045a181958a8e285a0c8cbbf02ce2f020c5cbdd0c122f7a0c3cbeb02f62fb20c2cbab17522dfc52b8b808017002c5d28b96801706b40da81ab16d6069c5ae819d169a066459f8197030e062c0c88195030a002c7458e89159d002e0058adc830b06145754195832a2bd20c8c1911605062e0c58b12830f061c5914197832e2cc20dacb6d16f906b60d581a703262e445c98b7f17022db45bc8b6916b62d245a08a47168506260c48af702c62be20c4c18915f506ae5af816916c1069e0c9819d1695064e0d381ab032606340c48b1d163e2c5c5858b0d160e2bec0668af88357066c59641a783322cea0cec19d0336065c597419d83322cf20cdcb2500062c9a0cccb3302ca2cd20cbc18703262c820c3c18b030e2c420c5c19103162c020c8c19503222bca0cac195032e3a247438acc832f002c56d4195830a2ba20c9c187031a2c3a0c3c18b030e2bfa0c5c19103162bc20c8c19103263a1c7428aca8327002c56c4191830a2b9a0c6c18703122bf20c3c18b030e2bba0c5c18b031a3a147418ac8831b002c56b418b830a2b920c4c18715da06240c58e811cfe2b120c5c00b15a506260c28ae0830f061c0c48e831d022b1a0c4c00b15a9061e571818594162b7a005ca0715a100260048a8d0015060e0048a8b001506060048a89001505fe0048a87001505f60048a810015001e0048a6b001500160028a39000d05ee0028a37000d05a60028a35000d000e0028a33000d00060008a310005059e0008a2f000505960008a2d0005058e0008a2b0005056e5068a09144905665058a071445055e5048a0d144105565038a0b143d054e4fe800a82a327ec005414f92e2002a0a6c9690015052e3d0800682931e7400341478ede000a0a2c75b0015050e3ac800a82831864003413b8c26001a09cc611000d049e3078006823317ac00141178bce000a08ac5e3000504462b78006821f15ac00341098ad2001a083c565000d03b6295800281d3148400340e78a3a001a072c519000d036e28b800681b3145400340d78a26001a06ac511000d034e272800281a3138c00140cf89be000a066c4dd0005032e00384db0009032600384d90009031e00384d70009030e00384d5000902fe00384d3000902f600384d1000902e600184cf000102d600184cb000102c600184c9000102a600184c70001029e00184c50001029625f80088147125c00440a1892a002204fc49300110276218800881370a7c0024077853a001203ac29b000901ce14c800480e30a5c002406f852a0012036c293000901ae133800880d3061c0024067830a0012032c1830009018e0c0800480c3055c000405f82a6000202ec1510001016e054800480b3029c0024057814a001202ac0a30009013e0508004809b027c0024049813a0012023c09b0009010e0358004808301a4002403d80ca0012016c061000900a602f8004804f0174002402580b60012011c027000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x87673181aa842b3994734420d9cc639a20ccc199185107c60cc8c26801706640058c2a833707c460741998876083410e8215033606645ec443b83e2304a21ac1f1182106ae73381aa84e3396413843159c920c52219ce4706290dbe722836e8863390c1b742959c3e0a52217ce1d05290c9e70d83268637386419342fb9c2e0bea112cdbf0449088e6de822282fb36ec0be831b1b8d05f60be8dd2885b3584215cd4b069734d4191c1b71a41086e679821a843333c410c421399de084a190cceb042106de10f8321064633a40db8cf886470c8c6834321864234520daccb90369081e65b820683eb32d40fa4325996207ca10fc423043e0c94657834b197d0c961928ccc8847326420fcc83083731b420acc590823311c206cc3107f7307410bc1ff1811083e5d7819683ff0c641fd8217041e2f445d681fe87f72fe45fd43199732089e5b78b82831b2c1c0c641fb960a06320d5c227035607ec73941ab835639ea113c227063207ec7384319835639e214ac2951c660c647144295852a38f2193c3271c620c647134327852a38ea17dc2fb1c5e0c6471242fb852a38e2112c2250636372a112c17d1bad088e111831b1b91088e0be8dd48443088418d8dc4844305f46e8421b843608840db8d0084430c8c687421b8642347210cc219043606dc67f421b8646343210cc3211a35084e1098219036e33f210cc3231a15084e1908d188423084410981b719f5084e1918d0884230c8468b41b5836a08441a58cc684230c9466a4207844a081c1a58cc4840f0c9466941f5844607d41a58cc283eb0c9466841f3844207cc1a58cc083e70c9466741f183e2086c0cd8bd5042507c65fc8bfe832f065c10c8211040e2f4a0cbcbf917f906360fa82fb032e07cc0c681f1064d0fde3008a1687e738ac4b28e2c878736dc6da83c31b6a0e9c6db43c3915a286a18fc3c3142108c650e8485046105760b3817302b90aee00087ab0f261dca142c6a30d3e24ca048c001050901e60b280ad012201e204ac165012a01e215cc94112860aec15c426d82ca09b215ac2af056a076a11fca1d063e08fa1b1c36114e20d8a0e0c67303810fc61b28a4906bd0fbe507858d152a090a1f6ca170d362a5c34c40ab82d202aa1f5c46914390f9e2308a1c87c711ac50e43db8d2e285a1e9c695142d0f4634d8a16879f001c3b1433d867a286a1e6c0010ee505fe0bf8974879706044eb43c9800a1ea20c1c183097903fe07f8a0e878f162c50743c58b1a283a1dec71514310eee3888a1884af231c12b4275800209d21dbc16702b90cee19d8a1a867f0cfc50d43418682286a1a2c34514350d0e1a18a1a876b05ec30d43b182ca01e207dc0fb141d03f607e8a0e82030404507402b82c600aa0ddc1bb142906860d08a128347068c50941a5834a284a1d7c1670bdd09a600382688757060c4fc439f932628721cdc98b14390e563498a16871f265450e438d932228721c5c98d1439047608e8a108237046c508438588c628721c1c1650a610e0638c8a1884171c4c50c41f98012130a0cdc20b03f22ecc0c28bb5172e2e6c5c28b6d033507e60fc8381070607e45b6819b170e2dbc0fa82fb032e07cc0c6832703e22c1451f8b06870707e45c08b8516da066a1c0cb7f170a2db40cd419f833e284a1bfc8ab03c90dee06280c102a90de650787230a8a09321a3c40b081227a453b834686eb28540b781c3037d04860908a1086e3102c53b8408864f0c9c58c4315862a39421b7c3151c9d07e60fc8ba0832f065c5a242fb85f62d4a1acc1cb14290d5e01c804305b10d5650b854306a7285c36d869686a331fc36f8c80869f364c4308d94869b09741e1811c80eb0b5c03a82d8869732f412e8cba8693323463f8a67190103e650780fb149e03e21a3c7af11310ce616f8a3d05b50cd602e81ac80a7014c5084333884a0cc20dec1bd14290cc62058a7308050cbe214840e865b27b427c425d9422097450a41fd8702218450d41a7942e1a6c55086968327285c4d181918bee1a4a092c809100a055a08fca11023e2924092418b86d60d9c5134187913a2ae444c400b865a0cbc0c3818b03322f6c0c8800b16da064c5ba81fd030a2e22005c1fd030a069c5c68ba300162ef2197cbf918050cb660a8c06841b2fe46004199841a0cb40fc8ba30332069c5c7432d977207e45cf8b9683f306645c58b6d033706245b841998312064c5bb418983f20cb4197819903360c9c0c4432f832e2d1a196c2fb16a90c9e5088b1500a62c5a192ccc9000e332a191cd03000a3412190cd110f5e344a18dca111b860f0c6e043199426388420f8e22862b39341688e4a83f739b40c18e6e835739d40048e76834f064c5bd81ab05f6069c5ac419383f60c540cb8192862b0bec5ab41979682285c5a18197010a283a188c26b02ae1eac44c430b942a1094180825b060705c40e181bc860328540e3804503710bee5a7809916a10bde5d48bab0baa173c0ad42f39a8235546ab8d471a9234ec53c8d3285e3056c0b48158856f28744d1866d13250a1614282b704e90bae3f382ea85df14fc34e42ed8d32285a175c7ed02b50ba63488a1685cf0bfc17a815885cb00e417f82d885a7119c50e407186b601c41b042d1936a285a166c591141d0afe01d8a1280a7014c50a42a187c20f7c0aa40a38826105c51340a1800a)) (q (ReplayFast.packedGroup 6 0x6ec52181bc806b285c01a8a190cea1c8c2a7825b0ae2284201ac56303be286433a8567141e00d402e81a28ac7158c12d856b076d15c6140825d060115be2ab810e83c30e9426641df83be07840c54567943215bc1de87230ace155a2b7c25d037915b620c8a128ad705ac50a45698ac60edc12d816b1429159e01a8a0e8acb011412a81ac8ac7057c12d456191ca26fc4cb455f877a09740df455d942e05844d183948ab30fdc0d145578e4e06822a9c28104ba06e22a8ca130a9f057c1db816b142905b60b683b683c720ac0428340804f078c013807102b1152e6998d530a93347c21141e3942204a4046812081fb03ec02780fc83bb30b461781dd03c6056228fc19f00d2068225bc419142504be096812f144d0c1e1838289096d138e16a8a7305b90cee50d833b14f60cf226eca1502e2070c0dd43f382f6056a1e1c3f31bfe124c29484dc83f70fcc1e1851f1aae35a46a884e2833707ec60d8a151426301c27b819b184630da2a3c3f309b9121e1e184868443147c1e1822085f70fcc17d417d878605f221ac1fb08690c8627383208427139c109421989ce0862230c4e708c107c60fd81f083ff07ec0cd418d831a07ec0ff419983f606620dbc1fb09ce06340db441583f6063420a42ff83f6063417f41f3831a07ec27381f31ac50c8e0c681fb06450fee0fd818d07f5085e0fd818d042d083e0fd818d041d06160fd818d03090bd60fd818d05ea31d2227c00b089d1136005844c842307ec273818d042110be1f9842e852b0fcc14a443387e610ca193c3f3064d0c6e1f9831a891b147c24644898a3e1222111c3c3044508961e18db30449150628f8dde8a77147c6f0417782ee0eda29bc6ef0dda056a299ca170cce1b6c0d3410182b612f43c6893881ff040451d80fe8a6310940ba81ac8a5f351c1788d488a1f22ac2874085810a285a296ca1d0cfe270c1cd4189943635c414981888a5712f447282968a530aa47064527831a07ec60d82168a4b128c1cc88a08a471064204451b84e210c413f851c889719bc50b400b83f6112c2918c190a42146c005452383e2002a290c4f71809147e6ec88eb1bb507ee5e683f7179d063650981fb007e063228ece6b0355146e0cd81988a33261c4bf89328a2f0a0c1b483f08a2b2eac0988ba88293052449d4391872e0e42017c02f005506560ca85450685144e54983c48a23286c3be850f8a8a0af2286c5091526130650b86d90981142650b86d90bfa0bb209cc39502720f6a1d3c3a71166286a283c033005514163c981568113022403d4149829224ca271cd671afa362c27141d7985a075c617450398fe1b9464041979836087a0c4cd771b0e36620c2c189030a065a27fc9a3142d13f604184ae89f3349c69d44f7985a072c617437d9b260df46ca44f582c60552279cc5718bd13c663f86e719010a966c982a51b29138e23f84a1090e36b4244822309c513b636b84ec89df096c1a1413b82760bb2276c6dd145113ae6bd8d8b1b3901ee03d83b089d336746d644e799ca09f467344e58f161f8a271c48f1bc21374270cded09bf37f470641fd83fa056226ec42f063609c4218820d04fe087226dc6db02b5136636d85550d9d049e0a081270da1135e07480e70789043e1ca810f05d902ee3f987ef145102de05b80bb02a913564b2840684fb1df413e8a1a89a7229c457827689a3259421487d8899f1de415d44cd883200ec16b44cb83860bc2264c965080d131e5098075095e0682262c8eb0809130e1dc80b3072112b60ba83b686f70dec25644c18bfa0f4a25fc8e711d2055a25cc6d315461b3a0e9c8e7097107360e681d304b512f64a2894702b512ee0ca8a0e89731ddc15d44b784f209d225aca1d090a0f9c259c1ed03d60552258c1c3038e096a257c1c3038e0562256c3b9072112ae5098039038e068a018c031005512a647688ef02ad129e3368a16894722b41d38a1a894336746cf82931b0e35bc6bb449d9bce37da110cddd1b72088224ccd971b4d08461088d88892f35cc6c4442d9ae63612215cd4d1ac5108e6918d36864b348c69e4321864a0c8220fcc851935106e6428ca0882b0bd4637441198b631ba206cc5b18e9085e10b8c4883ff07fc612434b98163092191c1ff183d087e6058c1e842308442168d74842307cc2158d6483e706dc1a58d4e836f06dc1918d38836f06dc0f98211043e33b20dbc1b71a4907ce1fd81f3084632ca1fdc3fb083e32721fdc2ff0836321a17fc2f5082a31c217ac2f50822317217ac217081a312a10bc20f07f630d2107c1ff042e30820cec165002608ac0ce41ff841e07fc60642f185fe1fac3fa82f505e1125646a84fc8877259c287431993de143218ac9ef0ff108f64f685dc844f12cc11e4189831210ea0cbc1891736065c18c8bb0841f0624107822717390a5614a831488670a54219442f885e10ca249ce031c2512467018e10891f3804708448d9bc637ca244cde31be1121e6d8822488ff36446d1447b9b1e368a23bcd911b4111d66c78da088e735ac6c0446b9ada35fa234cd431ab1119e6a28d5888cb350c6ad44639a8a356a230c21b1a5d06d665381b488bf32a40da445d98fa324222dcc7b1921114e63e8c92889f3144633444d98a631a2005c00b1881112e0058c3e88772e6c1074189887606245b9443b96de2e1a0d5ce650355) (ReplayFast.packedGroup 6 0xfce1bb887307e516ee1b6808d06c50b9e6a382e71a9116e66aa82f31a8e35242d38d270fd611442dbc1f51912327a29dcd470a6b14d46a4438789460e1c0f2435d86b629ec1ae450f84b6145c1b0808d02b1132e2878a1a86a70d4c2654207867a015c1a241f58b3e07d20dac59f08a631e40da8c8d08c2328c23482070516153423a8d3f090e35542478d690a76151a190c59f064116d62cf820688bf167c22f45b38b3e06d20dbc59f036d07ce2cf81f28b63286c0ac825b04f60d0a2d7c08f06bd0fce1f9815889270d841af831f0f321f8a032c06500c60692062cdf5043637f4249854705523832015c0c5009600aa2d6c345068209ec27e45ab88de11c42c5418388e2060a2d4c3b7045e0992270c3d5081101361b2804d06b5122e240848b073d11ae6938d4105e6118c6b4846b1af611d46c584871b3a123c2c684e10a8d097e50e880704bd14766bb8d8d08fe121c247842f04e2147413f8431063638346fe856d0b1a3674250834f1b0513ce646834906a213ca2d3cd470fea35222d2c933157e24d22d1c2a91c1103be25184cc81d703ac07782d68453279411445a18b961744148459f995a08dc65541998332306c611430d9abe3574186880b1435167650b89a30729166e50783a5007603e22ccc1610019162e0e481c5144d14ee6bd8e0d1b1637f46ce858d0ad9139e603834b142630dc61c84f71832087a25bc3090b0212dc50d44cb8272056a22ecd991b360d3c6c1842c83ab0c344038a1a839f073c0ea825a88a711742298c7f190231dc5338c6a891b268c4854109878a04241e3420b841615f2244ca1307ee17f426581a2844b08942464213844a12220fac1f5042507c60f88c3a8333066461e448d8a76123210dc53b1bdd086610c84e7043634c22adc2191a59153610c8d2a844736bc11142379426285c39f8237141d143605f858a899f0c5c2ad416d82be05b21ebc50d142d067647384ce80630acc018400d801a0672017c04b005d0c1e15683d7060d14d63f582e70fea0fca256c3d909590e0e33585350a9a0e0a0e9c80503a50d2e21a834a824719ac091459784ee0ae4399824c871f26fc1c74593934a0e322c8c9c30719163e33a838a8b1b36b4111441d883a060a2c5c4bd0bfa24321d7c5f7075d15064a2878f126d0eae4d883aa85d3285c1748394824714f42814121942204845218122890f121c244402f815e00ba17ec2f905fa289a107c20f042e0a6c27b8c1882fb15046d4817c826b04d4508458997562ea409a8a108a5337946f48dff092610bc138851d04fe10c4294831a8b0f082c55683ba89d3362c274822285fb351c17e8d4885f3352417c8d46859f0b3c6a344999a8e29e46a44221893208822c0c80b0b01160e0c385818612286a1f5ca1d070a29fc1f544e5918213922bfca190e8e1c7c1de457d93d228622bdc1310b9e283a2b1c5390cd6140a07fc0ff141d0ba655382e88ab70c2450d880b06fd026e04d81588aa331ac1a88c731911138629d84e086070c0c50a450f934a143a104c50f1435080e1048203144d14de408881502ad140e40a855b07050d26647834918d631ca278c50309e2056a27fc807096f22ac44d445198fe14dc64043f98ac622621d8c3f90371078e04983b082c302b40578154806b15440b08035143227a4220845503c611421abc07506ad078e27f8a19157e078c114435786ae05620f1c3f709fe28644c4880714360ad41d2827b03c612dc50b83951426057c01d81590aae071c50a45779b3a38346d68dfd044615b629d8dec88a3115422080350aa2058450c89e908ae114450a84ff076e05ac33f8abf0452201c50d82b5074a09ec0f181590006285c25e83530e4e01722a8c161006a129450c89e908821144224845708aa154433a8a168ad729b41a04551941e15ac2b688ab0aee15440ac8a13083212ac50a456d82ce15b45078a190e46285a2b6c3bb03ca09ac40380cf14360f1c042834114da0cfa2b5c56b1346285a2b5ca0f11ca15b42bd8a1900060fdc507856b021e12f22bdc15902be284a2bcc74f09a515de50d84a304f60d122b6ca190af228642b5806d0ada201c19f8577142515e6114881307e228422bbc0850ab9058647281608ae7046c527811c8ae31e641f8456d83ca0dfc25183448acb0d84537835e856b286c1a28a45067d05860b089a3142d058601a84a5143227a422084510892115c22a8a170cea284c2b28723141e15c40af8161121a106413e803b0ae6155c40381e50946133416a82b5008605642ba8a108acb15b440385648adb15b40b0855d121a021413e833e8adb15941db897f0c1215b414b457580de0fc22b9ca1b074a0d122b8c3b70c121594409897f0ada24dc3cc83f1142115b60ba8a148acb27044cb4035943227a401a8a1b100e23942b28a168ad71c8c50b44bb8e4615141e34085810a12ea02eca13083201722b4c00302b1159650c89c10cea26944cb454f8aca2852114c67f1382265a0efc00306ee056202ec03b033d00de1538228806b114422b8569006a15b424d849f006e28644f4849b093e284c01c81df0342068c50b872f00ba19d41de825d142a06fc0228a10806f283c01b854e8ad315a450945679346265a2b1c7ad0621153e50981df034208cc0c58421142900d62b68a1913d2126c24f845108ae00d450941bb942a))) (q (q (ReplayFast.packedGroup 6 0x19363d78a130ba2172a325c1230b8d192611184de8c8f349c322c5510641064650b86710e46064230bc185043d184669f85e39aaa16a22f0c2e30bca169c2118451083d176650b8c5506a2184224ecdeb1bf2383c18d8295042a06ac30982fb1c16379424e45d1894a10042be8a130ba203bc0f245d1894a15f41bf8a0e8aeb239411440419422284c0d0851f0b1606bc0d88479023e04ac02085748b5b272c3cb85a485bf16d416f45999b1a367222fca1b074a16b2009c013002a166210cc45f043116ce2d9821888c3117c23042718b66118210ac27104290836138820c88e7176423945b58bb235f22d4c5d91af507c60f885e2833306642f145a1994a16d22b2cc390bc114362d48a1c8927174450743d98aca124a04dc09b143103060608a10851b0a3450e40c7818e143211dc23704750aae39e82aa815f23a4057416d87b205b2298c5311429167e2cf8188875715b429442b188ee121c6bb8d8d1b3a125c30b41f59946327c2da81f480570ac401542ab91620eaa148ce051c0e253470382910b42252c15543c9848a12f41e4815a897712ec507464381a2055a320c55510ad18fe23a8d8b0c7b121c6ce863b8b1a137e6fa8de50552137a14dc29b0819165e2cb8a0e826304c408f463982fa18de2b68de91bfa37e47068e0904ff0c6c13f43c98f1e1dec1e444eb8bb213ac2c641a5834a28ec0d1419b83361782273c4e70bc117966a985e48c47349c311463586a232221b7ca15183613dc0db404380860d9213fc29505f609c41b7821504fe06aa314c1a10ab218a209fcba9027a04fa319c4db0d461a7c0a4409580fe078a040c081012915a62b48a108c0318045084573928a1e3449e4569812e09542b94205840a15a2318c0cb01860324080462f864214d2305c1c50c1518b601f83c683df014c0f74629846e0ba2057c669015d17366a38d490b4e1732312c3530be317c41e3454b942a306c27b82fe861b301c5098a15183613dc18644998bca12642a546239a760b8a097c12f1421183e2d984610c1d187e65185b48137199c39183bc809b086c2944043809a010c04d461d986e178230dc31d0c350b8e6a885e485c30b841718338861b087c14d41f58a9a07d4186461b81260d6a30bc58d1b32185a2ebc605128e17f436c83b48a6b34fc231828b1a3e360c693830d1a76364c6ca81fb10ee351c69f84630516347c6c18d27061a34ec1be853503f5077e6c1852f03be355423a85d9090e35ec2478d8b0bad186614d8c6083cf1e640f3461782fa031230ac29b08210fce6c98d9506fa0fca309c36f04fd0fce43b83f28c23104420f444d9aa217946bb4377897a24e20eecc0703fe06642f185bf09ce178463281cf194616d42a68d3f089a114c2d9846108d20a2c6c18a13036a07ec1be83771a76077469382f50b6d183e6c18c7709e6328c2da854d18e632242338d3f193e35540fa85d91a4e11cc69d81fa87f731841fd45d78aee151a1fdcc6b0aa231cc2eb4321993e07d216fcd8b08fe1284243858d091e15b46fe8e0d0636146a09fc13f144d0b7616f8a4105b9046e1fd832081830304049811a89bf123c2b684df0a8d183670289491c0d13963f584e48b3f35e46c3845d0b3e3662305c233034102be30383ae8063012c05780308ba70f6c1e982370ba5180e18c84fa812302440aa4601812e15ca2ffc423085517ee2b98a108bf331fc36f8c8086e704cc1b980aa8beb351c05d8d4889870c5c1cc84c2896f0c5c25b412f825e047a2f9caa3054917c6072824c832315144d981908bdf22ac1e340e18222056a06fc0e101bd17b61be815906ef364c1bb8d94854b030c06485ea81bf037c0cf41df9b2636541be81df054917ae25e893d052e1e34302815a8bd3181414b45e7934a285a2e9c3f7034917363f5815a8b471fec46088a08b3f0a4c6b7446b8db61b6427687e902b502461178090886337d46fc85a286b310c413f417f86b205fa186c30d0ba611aa28ec5d30a3903162e980c4841f17345b6820e836b0c342e981b48a53174c29443c38ba60f0a0fdc30d0ba607ea293c5cd16da149a2a3c5d30a8d10ae186842a88e70c34239428b861a0a2a0c6cb6d031910565b685cd08290bfe5b685cd05fd0c8e5b6832287f72db42e683fa842f2db42e68216830b2db40c2429b8b9a0a6a17ac5cd16da0bd2227c5cd089d002e2e6800b18a231a2108c30d0b9a2db42cf821084e3174c138427f8ba609fa2f2c30d1acd178e2e68c4e8bc3173462645d9861a35a21f7c5450e460fbc07283c687df1c8c1bc85d907dd17763038932870b28741f18a630709052e0a585ce89b71b6426d45d9807e0e9c16b402b806600aa2e8c723115617420f9c399099906de2e6830d16da06dc21585d503e5146e2e984330a35175e6458c570821106e20d81f48b1f28744d1858e80830164020809a8b27287440385928bab126469945d39ca6273472a444d8b9a313c22641cf98f20d220e6c1cd039e062a09dc141027517463468379078e039413745cf872a09bc1ed45cd9886112c62245cb883210122e4c56d1bf9171e3d587ad02ad171606480c30979107e20f8320807f00fc50943cd82ae14dc1e645bf96da16fa146c4850519170e2a68d3e8b8319c433981568b7f06145cb45bd82ca055a16dc419080d00b649c8ab512750096016802505b5) (ReplayFast.packedGroup 6 0x385418d44f193661442260c47d144d03c607885c6875735e46f2859f1b0e05f46cf858d04260eaa0d8c54d03610cbe20c832e832f0d2c0cb8564877f28441df86008927360c2cf84a102fa088c31b42e198aa317c1708a1688cb1c8c1dd43398672285a175cd3308d211946a38d490b4e34fc3f5854d09e20b7e64485a0824f049c17584a51b4a049c2be8a150852385420d82de85d70bac4038a1c883706145cb438d8c6205fa16fc2eb192a284c50a84f7180e0d2c30e8c6b03fe06646328c7709e6187c68f854d0016114c10c8d331a7e118c3fd8d83100e39042128df50552379464a8c6b180e07fc0cc8c6518ee13cc30f8d33142e315462f85510642156c16f830d04290bce49e8aa312710bae0938a190ba228744f2838c85d3153430841b19a7e06c2155c60303dd07ce05f85fd02fd04e647486071275049e50984191432165c0208a151426049c0f98138824f37942ec8e411432165c0208a15027238543fd8d831b4a285c4d9842505520d446358c0703fe066462a8c6318ee3234005845b1a3e118433384291a6637d450984f70076306c611861d18be15442d0854d1a7e118c2df830d0822106c69385351a760bcc6b78473105607ec26081270c5104e655c8809142e26cc3338429084a259450787230a8a064409c853305d20f6c09285c70976124c06685f30f1a23e43ef84d105d61fa444588c7055613b22f3c1cb0aad17662cb88070081165e50b8a1d143219fc4e08593943a27942c9454985d613b2275cde51b06362c23f864e89cb355423944c38386077a235c41f06a2285a16fcd2905e634ec23984c305bd105650b841508d5130e2a485e488d70d4420f4127838614ba083c6c90da2041c09343ef855e130a093c93b0292049c0ad438d943a19fc4e085e70719085663585d8835708540d5437980a6134216ac48f1aee151c6c68576827304e450b413f827e2eaa107c2af0b9508362ad8d3e83633554275407983da01e209cc5450e4604e20c1c235030504861ef83e105420584049800c81e3059415040ef84261922075c4bd097e24ea072c9a10ae9037e23b863c813b121c31d404192ca17445098d1f1c2a027450c80e503e6285c02083ff054e285415482d5058603ac6c180f1142226cc0778a130076121412a809703d605cc0ae820107ee199c36f82ed07a6037c10640ef81de15d472040ef942600ec20c8c55084a13dc69989b31b4a301c635866706a2037c5c080ef0b7e0d2c30e8c5f0aa206c45cb40f192ca347c1ff80eb1b060b0c15382ad05660904508822f0cce109450984f71366369420c81610126083c45585450e4622841ca831f07ee0484078805c841f15d462a8c07170216fc1a5861d18be14543338d331366284c01d8e41096a31ac1a880ef0aa2083c5cb42d5884a37d450984f7054e34cc0f98da50076385420c8d1f0ba2301c0ff819900160b541d288ad1ade22844608b97030a0d2c30e8c6508a6315444d8c5f13ca31e41a48e4108c20c3420686350b42153464a8de50c5d06c628a820e81bf284c01d84190a8a1c8c1ca83f70ab2017406f81b1035e03c408f420f980e07fc0cc800b18c6114c63b8c8d08c211a42d0854d1a7e35542398a13041e104420d8d271a760b8c2da8d8b08fe12842c68225018a05f42cf842b0846306c08d40eb85860a9c509803b083223043cb84e511421f643f188ab01b6122450889b30cce03ac11b83538cce136c1f643398a8a1c8c17442e1881a18d210ec5090982083611b808501f103be6a480eb046e0d5428485cc81d7147c07c82f1010a1302020ca1301ca07cc01d809d0832133419c80ef07420eb4450831f1182284410683df07c2058450a842700620a841178093008203ac090420d942617442e542098a3e05620f9c2af03e505fe33384db0d39039650980e507fe283c50c8a170e46151420c88ab07de26cc54188eb12ca199c2f9835281cb283c4558a19013a284c20c896504120abc450889b118e22f44ee8a17136615143918379097600fc072817f084a28520bfc59702fd082650985d10b9505fe509866706a60ba40d385f30ab211ac27688f902fd052e0b182a0813b027450b87af1426106450c89e5029607cc07781e4829719d44f289b30f5e283c2a28723115609341e383ef007e0b5c1bf8393029503de106821c813b347c60381ff0332002c07b85bf0696284c50a84f70c3a3194229830d18c231e41a484610f5e283c26683ad0742106419c809d0cae109c10185d11c2a285c3268e4103c207cc6d282e1041234cc6b78a83055237946fa8c950c3e153429a83211912315420646538ab20e52104ca8312ca194a07bca19142e26cc3d78a130a8a1c8c32a84cd03c203dc104805d0eee0fdc3d685c10729195650c8a170f5e284c20c88ab07de1c8c2a2864d150623ac4d989650cce17cc32a46579c82193454182a91bca37d450b87af1c2a284c68f89650ba2301c0ff8199001631ac1a8845b142a306c21484f7184634cc30e8c6518ee323423086530cae259432688eb150617cc50b8a190cce26cc3d78a130832151439188ab0caa0fbc26680f700ba0fdc1744657941e07cc0f085bf1b4a35bc18683fb0b42153429a841b18aa104232ac4db0d3a17f42fb815b0706171a2f9c5f30c61194e32585ad022e02ba328c6070b8d193e24384a10c75)) (q (ReplayFast.packedGroup 6 0x40b78a15009602440a48011143219d422a84410892115c252849b093e2a142be817b08ca019c4b289c1012a09ac0b3811702aa14643cc857106ba0cac08981e280cf2864391867508ca093c50a80450096014c699827d0276201c4bf826b02ce045c08a8c0702aa0a5c00985bf061a019c20c85230b8a12343d782c10592250444e8253115e229c4ae895f062a1fdc07480e7048602142b581cd020a096a09dc9a30ae904162e881a280cf306c50a84f703e207fc611861d18ca318463c83490016114c64a861f0432004c5bf8e15100e35c45218045052637d46c18da5063e0d6c263836100e22e5c3cc84af02b20cac28c81bd010e019c0f187b718d60fec70281051a920c845d484690ab610541458d3f1a5211d46aa8d3b0b520b8c6c58189094205f42c6821b044a37f4248813b044210b42158d1f084505ee000816f012211542248457141e004c011815506c200d4086811301060e9407f416f943215f433a86108293285454281088283286c20c803b0aae12c422f40878386021a084c429054e148a070ca1b100e132a043c16f037901ee043807a812b268c254899681230234049809080ab01fc07f402388ae004c1b68090802300440728a188027024c0094011942a11542208449094a15f450d80110f5e0ff42008055012a03842008a1b000211542208457056a12c41b68553006a008c0aa807f067a038c0f18a1081c3038450c86750e460ef412e87af03b62854251889d14220c7c18084c702b212bc2e882cb0345038619e8207068a02145088a190cea1c8c1de825d142a12bc0de860914360c2c29a89c10afe268c4728533051217c42954095888211540088a1b141e0ad41b680351436025403f8240812b0e9419e4055943601540028a1b143219d4232872303b60da415a80e10a2e284202aca0f06d20ad2008ca1b142a286433a8455088212942be8011000a0154542827e80ab015450d845508820da415a4055941e1194391836901c1004650d8a15143219d422a84410892126c24f8275012a283c391828104ba2844084804b0022109418584dd053206b418083f1095e143c1f280550766099c2c54011821215f4252844108aa285450c814112fe25dc0f284a3067a081c04284af083200cc008414191ca15f45428275012a283c5088109143219d43918465028228540258a190cea1c8c140825d0386157c1d880630066068a0a0c14112ca148a0a0ca1508aa1104224857d0096058c20c80330a0e0504140897b04d60e5408b8115000605220a0c38705ad038619f8345010a128c1e385f1049a0794067898712fe25ec1358117022a0a5c34e814101c1042604a8a0f0afa078450c867512f625fc4c38a850892110422a8a1504ea28443918281083209fc291896509ae286c13a82931b0635c464a8c1b142a13dc0f8809516fe16fc21a8c230c3a3194507857d094a078440e8a190cea0c346308c790692187c68f854d0016114c10c8465150a148c2148d331a7e118c145847512ca09fc6fa8419180e38544bd897f130e127c24d84570892110422a8001172e2844391828104ba36940bd801d038600d41a885350afe0aa4152815505ee0bd431a85b9064216a46938d8b1a7636742c68225091e0a241b3839d021202143124109867e078c1b581090f32186c18f8113113a0dd43d88c6b1a920b8c62a8de5036e124a26bc3950006071c02280390abe15643048149852e052408743959436096c19f8571010a0a141ed4367867a0b5c042862c8513128c269833d052e021434f85d283c328644d18574812b078450d402f82c200bc04a815484eb286433a857d0c21024601a8154804b09741858a1080030ab42be8a85088211542188a170c16127c24d800103c2286a008c6750aae0e542ac4001802202444bd8275143219d450d8a0f08ca1c8c3178a190cea283c39183bd04ba2854144879906d60d9c0e68025141e285450c87230cea11940008108804b096c20c8523004a259426b81be8c5f0cfc1a2808509460f1c067826b022a0e5226bc6090a3104260bd8a19141e207c4bf89870a46259421085190ae624f45138609022e001c2af85c702ae14d402980cf09a61f7c08484d702b5024650c89a30ae9004600b8011002a0242308c9a30ac1182e21882791435158640985608aa7286433a87230aa5166e50c871d0e8e0ef229ac74f04ad10c60728a1884ff1094291413b9bea37ac6fc84311c1e09fa087c10f0276056a1c2c535143901662be89e50709015e11b87230b36284a023c057008e0d82024c05900920d822b5ca1b0ad60cfa0cbc435142a306c61181968c07317c63c84f2898f007400c808d04b60d8202dca0f0a8a22ac126405580b6015419f412986da023409480aa81fb284c507803b01fa131a1b1ca11011a0d8c02c811c8c0316fc21a8c230c3a318417a8635142d17663058a128a3738340ebc31b03ad104e2108413080d06960d28a12886728445cb85150645075e219851b06b227a407b41d1985a30bc50a81d703a11746031806903750c16182837a8b430d8418f87d88a6b120c13243c984ba14d2072c80701c909164e582450c820f2212fca1d0cea279412f4591943a19fc2c841d183a205620fac46103e9098e12a82628b2f171c0ec45358c1206b20cbc197077f148430e40519422014412a83be8a23) (q (ReplayFast.packedGroup 6 0x23ac4b283e912790bce25e82f2808f286c12d8159008e15aa1b3c9cd090a0e7a0cfc3f7033d00e601c81c703410d864538a2881b7036c3f1435b91ca15ca1a9c72305110d2650b867505d9073644e8abb113505060a083ae808b286c12d856a8053285412d8029008a109c0e681be866b2594205432f854e285421484028153029c05485c711821f6218dc48b0a1d028e23e8479044e028c0c142bf8002094a07dca0f046e0afc07d43159a7609d617182751a910c4e62a840d0617106c18643039bfa124428d414d8fb205343f042f58566141a177c3f51be9081650e88e50b1d07d662f844f08a606d430181f518fe320422882050aa10b3e2aa885f10ad06ce40981b2859712941f082af08090aee184838a854b02140d3428f8842109c5134289942e14fc299428784a6102c4b289328097385412984de804f284401381550256285412a804b06e909de13b89e5143106b60d6852e813b37946c6847f01d2027207fcd771b1a11fc243848f01fe151a13bc4a70c22285a0d9c9bf03662aac1cd427585c617843f58d4684db0a4c6cc42639422121404b825500e204740248158815704d40554261939a12042d24253884a0f54205425185b6284a11dc2af05b508a601f8242844f11e4260421d8a2a284210bc19903fe301a0f4c03f03d108561eb821c80d3085c03441f3819607ca0fec353142d07c61318a14810f021c50a41e788ca28620f1c2a7065d060e1d4818282ef0f740f5817683c3287414383e682270c4c089407b815a01ea094c083025107462c38a1882f705ec6c941b3871e28720d6c021003a07420b7c16f143503be6f28d830942062407741a38f5e172a0c9c1170c8505ee6ca837d03f905c633a89a3073d05be13c833c82930b441764029837a00a40d64127824e0f220a0c609035904fe50e89e510261644560852c82770f84198411380fe01e2086c9e9143104166c6847f090e123c21781ab06b20c6c07fce0d1bfa15b42c680e985263672070c31f0772227204ac7990f2e0d7a048ca1d0cda270412840698c020c82033c31f11820d82031c6750acd00d60318069037d00060008a12804f28440b081550096047a000c001142d008e50a84250a2e0c04008400188320002008ca15095e05640b881ba80032844011816f002209f450c867500021154220844908ae12942be8a15084a009c50a8a1908aa11040728034804f0ef412e83030602019c25180e1094a128c50a8023084a286433a857d077a097418183bb02de115c508800108aa11042248095100e22ac01d80310122009c50a8425095a05d42ae81bb010a063c07c402782c20554013816503c60c7c130811507f1025650a842504ba0c041818a1b0a2e009404a815881c3283c07080ff0a2e0094287815906820c7c042807d034e16740c986a107ee09b425684f50621019e0f288071436143c270831f00cd0256041834080cf1ebc44e40358e46050450740238046286c2184023942228540b78011143219d4000845508821124252849b093e15f403380950152029c0b187ad0122008c50784650e460a0420c80ff01a209740748a190cea00040b7809502c605243d68023141e1c8c140825d0afa119406880110832019c50a84550892126c5428035003e131c1b6831f07e215c426881e70a46154c19a828f059207140cf8227047503a60aa80e9039a154c2af8259084218240c58007020a0d3409b806b00c904161fc889d130e25fc49d853509a503a61f8857106c201b418f84d10aa603a42b5406580ca096a074c07d095d008e04884550882112422b84a50afa004c011815506c200d418f8083113a061c2518340812b285450c800108ae02545078013006205544d188e502ce09ac11440e7849e055c13582ba812b15f42528a19029203fc22b801102de285433a872305020974073824f08ca019c1498d3304fa000422a84410936127c13d8de5134603a41b6836b039a00d42a9855f04b210042108609005e38540c5813f16fe001c04a8c1b142a13dc0f8800b0b7e10d4611861d18ca114c12786310552268c50c80ff1ae219d4391828104ba11946fa8d83192a36944bf826b12760454603830d18c231e41a4861f0432315408782e10006169c190815908d2156c1ba828b1a7e31ac10a835108ea35546948b971a3e121c2d48d3b036e123c6c582e30925025615d81e5012a055c45788a7137a045413b890c81d315ac08280e904d50416042824f0576064c0ab40ff900e0dfa074c0850325039e40f89a311ca08a2033ca1502de286433a800108aa112422b84a5150a15f4025806702ca207c0aa817b006a1c8c29c84c70aba0c7c1db8419113206cc0744067800205bc50a804b012211542248457094a15f403387ad01ce12940a48067143205bc69980110afa03fc154897b130e09f40638de51836285427b81f10016286433a8c0703fe308c30e8c6508a6325468f82711c2a1eb427f8d7108321c8c1498df51b06369420d830d18c231e41a4861f0a9a34fc231828b08ea121c24781051a8e35242d385cd059e1fac24484db05dd04166aa85a91b1636742c6856d1bfa383418d82950356184c17d8e091bf237a40be818905c634ec69382e1064103fe4d188e50451039e5078013004605541b08035063e0434089808301ce2272074c7af0811039e25180fe80cf) (ReplayFast.packedGroup 6 0x97402981bf0c1209cc0dc89651a661c8c0d385390a7e021462a8217083232540688d831902286c1498d7106da001c29d833b04fa039c720819b0616180c62f84690c3e0c4c14585b708ea08342f18d8b01de0b8c69d8d1f1a4d04061ed8341020205220a7c23b0a5104062fe8100828b2874102826b022a0d22075c05304ba079c06883c1083232546c18c8114360a4c6b8872318aa069c10b80850a7e14e425f8de502a6014c12e81e701a20f0439181a70a7212fc042853f1836315410b8419192a360c6408a1b052635c427b836d06d612c40df8273037218246998965084e1084318853b000e05bc19d827d01ce390407580bf0006035c17b825b14222e5c01a837502d6124463581970762308c234861f09ce0a2c62f84750c8a08342f18d8b028a34cc6f282a91bea306c2c28d1f16fe349c603854b023602e418a8e150a46051a0a2c3c5007605840d48235025d03ae25f863101d6056c25e89cd02a217f40638939076a243c18b89a9135e1f043e48145029e0d8444e415387b60d0413e827b05a20bb4063811503360c2c3018c5f0c3e0c4c2db830d051611d408084af01a2055c50d846f08e212fc2e3815303c61f5c3df843707b211aa0a9c793016239040e285cd055237d420c8d8314360a4c6b880531a6608342f18d8b1b3a084c247815312ca0a3c1798a110a4e0234099834c82a70aa46fa83791b4a16342b68dfd1c1a38540eb410187ee034425f8053037e09cc0dc860912ca040406b8115034a055c2e383c5033a21e429340e786920454073400781a2069c29c84bf0a7e0b4423882ed03160fdc08a85fd000e06940ab85c702021e4c06b80db12720f140a984d28783286c12e8723053212c41ed827b142212bc15285bb05a20c7c1dc83c1076616ac50e8311834e0bb429c811506210a9615283408a5b0f041d985aa8a5314a4025434993460d221edc723056a065416883da8a57285c33386df07d9067e50b89b3034e067c1e9437787aa0dda294cda50b19125e2bb81d68607362c23b8d9d090e16341814147892e051c6cf822304260c0a293c79301b50cfe64a8a15142613dc0cd8619062613d215ac345056a0cfc5078085074e1c8c1e343898f5e0c7c1c48898872b1c8c1ca435386a6285a28dc57d0a3506de38388988173087c30a841f1a6617fc21881b6801f003c259815c816302c405c826b138228644f283f9142d11761c98304828f11740a345239af2347c2ff451b894a2262251c4a30726228228bc41906f1144e6c1859e8a1f13942838472895b178c25685078baa34ea1a5c34b0aca306c10f44ff8dbe069a27aca1706a216da279c5570ca5067e11b819e85a70b444d182d289cf1874290818489bb086c294404d9bca35c450d85e30bfe11dc0a384871b1a03a40be858d0099135e04285b0899716340a3856d02fa0f0a263c7af054e230406d44c198e60b7a0c2c1850aca306c30b440b889e102a1eec3dd143505064748140804f009c50a4047808e286a256cd570b5112a66ab85b488e7355c23944a79aaa16d2186c55b061912662ad8d40892715341864217842e318a246c21718c9002e10b800a83330664632447d8332002a208c527082110d62938c60869716fc1a543bb8b7e10d20c2c185069501561dd8156802b005402a42b785420ada235c08d142103ee39180fa82e305c450e41b383662872132ca1d090a07b418e82648023004450a42cd859a283a233c26514390fbe25283ee8837347c2454197992a085c6358467083616cc0cb846a8617085c0cd847d192a16cc30f830b0919102e229840b0b6511ae235861e8917085c0058c5518c6114c23086030916065a248c185086912366328c61039d122e0c28b96876331ac1a883b088fb002c632845288d7319463b84f2831b28445cb851503190ade50e88eb056d119e635800b08b6114c1a88c5718c50126508808d00920472232c2ff08d50ac66998d3b0839092e2ff82b0848f091c12588a083f3109c1e081f888c7109c0fc445d892e117222cc7af055e228222bc42505b509b66c181888413284c13d84190411051e6b88a1b092e09b2076c0ed028d115650b85590add015650780b700a9036e06d87d8884723ac198441d89320b8a18bca1d062e12941f141d58b02075450e440f85c617942ea8422875b0eb411a841c878737946f4852913d20f0a1bcc2af094a103a0deca15037e0de40de40118042007400d842500211146252820e8893287412f8ac30b250b3628982cc8883044c150443197562ea42c4857b0a7510ae20c8a12881b1164221856a860715b418142bd9436010413e82bc8817180c30f4403894a15f444f426585a62a14132410987162a1408443fd863e17ea1fdc2d113460faa01cc03914250fe64728062861b118c23385d51a7d0b865cb818509ce0c34170421f8b7e087a1fac41904a507ce3918545136607ca079c0f3023d01de092804080db01b403b836487d3308c30e43218c3e3252170c2e106423252023c309008d0f963a784ec86cf268c47283668673156450b89b306710f766c18d711aee363407482130312088c2b6849109250f362f78a0e87771e1c3ba83cc876f22ac2d143b198ee32321d4c9e509fd09e613c84cc873f0a840d1439b91560e562a28594871f286c12d85af0b610ade4e082b6871710a415382da86fb))))) (q (q (q (ReplayFast.packedGroup 6 0x70c14483d700c212bc2d88005010a056c11681a70a0203541fb80c30011023e06a824280fb07ac0f6844300cb09042e5403d91d624e2019ce151ae2286c4b287bb047635246d282e301fd00b650d800713ca287401389e90832347c7208c950e0227744f1825d0e46014c0dc81bf04b21824075811106ea12140b98033005a058c06985011422025c032853f097a01f420288eb06ee00f43cb893f127226fc1ea8a1c807b039c01e82e506520f6203ec2ad07fe12d2032ca1b045a069c1fb855909560694114825b0b621b7c032403387ea1064042822d07ee03bc25580050c620564475807d0482172a016c48507ea0e2c50d802d0a7e14e425f81570b8e1e4c49c84bd0006149c12d85b1011e019a016c419143608b41fb8559095613bc20c803b006600fc16483c7080a2204150819d0b79009e00389e913ca287420c8d1f1c8232544ee89e314361c8c01381c7038612c4022834504f612bc152807d0d4a1a7c0888965009e04ec1204027800e27a44f28a1d1a3e390464a89dd13c6097402981bf04b21824088805904ca052c00389e913ca097402981b9037e1c0450e83f50c1203ac1c582591a6610647208c951c2a27744f18a1b0e460164242828d04ca23ac1ff82a103ee00cc17a82d7004e021406e832b034e02540a1893909a60ae4126402784ba014c0dc83ff08320a84019807507be23ac1ba81bf0c12096402280030032009c29f85390a0a0dda013c25d00a60dd41738a1b04b206fc304863118aa05cc68f82931ae2069c0a18027042e37941548df51112134c6d2802d0336360c0fa4027804e07a427d831903dd009e12e83c7004d04466f2838b1a6610641fa8e1514360a4c6b884f71836002c63583510e8e16b422d8a11172e360c13884911846187424683b10c3e124c2e1828b08ea04042f18d8b1b3a084c26f858d1b4a0abc22882cb07be0c12080cd490bea1ed44dd85a481eb2874472817080d715641e8406188e207140e48a1100c216ac113849f03f10186508808d02660ecc08e404f89aa2a142044007800e033406a8035855607a2003c007143a268c4728090801302140a183c70486229c06b8111009e09ba003c035000e050c50d87230202071c0e184b100c20b440f380d100d6021429c868d032a16c413e86df00ca0022035c0d114360b4425881c3038e050c391822d07ee03d450d85b10dbe01aa080c25d00a606fc14c81b90c1225942d64035800e050c50d8723006a018416881e701a20404042822d07ee03d2080c1e701a2286c01a806105a212c40e181c7000e050c39185b106861b7c13e806500d614e4346800881eb030c1e38243114e035c08885cf009f07bc002850b095e08f402785da818703d402e40ab8386071c508852d04c5002625f8009121901ae0328723048604a45084009942202340948373078a16ac00484d280cb02ac0468a1080c3286c258800702861c8c1a0834508be021413d83c7048612bc45380d7022204d42ed85df03ce10ec06881ee806b10640038a1b04ba1c8c02981bf053206e43048965084e10840f380d1006a0214061814f00ca239425f816500c2126c35186db0db228442d2878d0ae2056c23c80d704860374097406580a609740df8609000e06e44b282990d4628440a4893a806b079c068825d00a606e44b28299037e182420c800714361c8c01a82d1018614e434684bf00d6259430480d1097e286c2388421084e10640c5806504660512035c19504fa24340a48a10806b079c068825d00a606e44b28299037e182420c80070286286c391833d068205bc13e806b0a7e14e4346868f097e18c4063890d02b6000c06b8045006a06942bc83c480d7034412e80530372108421387230202126c0c5806b0dbe2844134812d027a090a080c0d104ba014c0dc8965053206fc30484190e46040420c855901de0b242628630820316740a888eb098a12fc1f582b302ca04020a8c25d00a606e4210842712ca06fc304829908321c8c318815101a2097402981bf08321c8c035806482a3062c0c1824301ae136a0a7c72314361064029825d037e021406180d103721084213814f11ca12fc0b280610936062c0358064829f286c19587230832014c12e81bf0c12021406181b90842109c4b28299029e10042668144829f286c1b5825d00a606e44b281bf0c120a6412e8053028a03741d6812e80c323ac26283eb00c209020a4c1430e9e0a140a284d30f821f241f7889c828b050c391874f0d4618cc49d80d709a60f12061c0d1045a17dc07780c303de0c643138620820301840aa406b828601ac11983c70486229c06b81110bb607bc21d85de81df0fdc5508559034a08a406b85ce80cb00e403240eb91d20eba003c723143603ac25883db054a0b4400381a705da14e42fb81e701a214dc0ce815681d7001c12e8053053206e44b281bf0c1216b2073c799071d001e029872304ba079c068814501d62a144758c951b06320450d82931ae231540d38217010a14fc00381c70386071425885b1008a0f6c168843908e21114237827d018e39040cd830b0c06317c30f83130b6e0c34145847501ce0a3c50883b30091039e50d82931ae204242e68de50832360c699820d0bc6362c6ce8213029d001e029825d03ce03441e08723034e14e429f8085028a03ac54284190372109c2108e150202) (ReplayFast.packedGroup 6 0x22ac2a2804313d2279450e8309063a26cc01e824105b60af2021c4b7143a239412f403d82760af2003c007000a22ac01f854504ba1c8c029803d079a03340f7850b065a07a2003c00713d2279450e84190e4600142a2802d115600fc12e8053142200ac02187af01a6068c03a81ef07be0f8428589b3065a13cc0f481c3097604ac0354043800e27a44f28a1d07ea37d468f8c1b001613dc5cb8491184618742468453192a0e2c6998e411c2a1c0439180050a8a00b4455825d00a636941db806d0086071c0e18de5055201bc15982ad076e369450e8a1111561c8c029831f114201cc1ff83e10282049406684bb0736058409840738552347c72084b518d60d440f9852f0c1e315462f406f84c631ac1a881f30a5e183c62a8c5e80db0e2c1db8d831b4a0fd46fa8d1f001613dc5cb849118461874246845304e234cc70a8a110832151439182d905ae172c20984d504fa23ac1548de51366031c60386530c2e071c0e181c506ae18642f6852f05e205a42fc81cf08d206d430f8d6f0b8612c427281fb1a7601b418f83b30fc61e340ad8571014617c2036c2630c8d01ae0b0811e807f035c01f402b94220ee401580c10542083a021c00508321c8c2a2802d067100fe06a8394800f2844002825d00a6001c01f83b9005603040358448807f001c3d78a1108321c8c0028545005a0974029803f000a001c06988ab063e227c0c88124807f00fc0e1804306ad00fe002803e80d712941cf4043811a17ec021811c80931ebc01b403f88321c8c2a2802d136613ca01bc42509c1001e50880051156097402980e10892001c01580c1094a0a841074007800a001c2248df5115628440708c1b001613dc5cb849118461874246845308321c8c2a2802d1a3e014c6d283a9030e07347208d83007e071c0e182630bda0ec42308049095e0b9c01b8d330f921f442348de5055201ac2e184e508ea121c247806d11560734258827b09c601bc1f88261024d01b66b785e31b1636742c6856d1bfa383470a81d6807f0014455889b030e001c20c87230a8a00b412e8053037225943e4803e80d7187c64a40499422097404685fb069a010e09a805a807f15140f380d100d6049408c8284800f00144558a1101c2106412e8053084a001c01580c1056e0dc2003c8ab142203841d481cd143a284412e8053053212041b181c3095e01c4141806d0126010c00382dc805b00ec01f83cc800f14c41204005943600141848a1d13ca07541848204800b286c0028393000a286c1d18a6d073a001c0e281c90e46106401689e913ca2874113825300e500b60028a1b074629b41ce800709620e9c39180a5143a0124069802d093e16ac15a80d503d20aaa016c723000a0e9c0038a1b073a0e8c05280490f8228740d183d511d6034c3d78d1f0f8a07943e3828505b634cc016860701da069a039ca1d143612c40e181c704ba284403981f90b5501ce02282b507c6021406a88eb034e14cc25e86a30d3e0a5a024c1c5039228741138a1b0962070c0e3825d00a6073444e831f06ca0124257807301ba127c2c585ab0186011206ec1c5039228741138a1b0962070c0e384630b1616ac02280c384ce021427f40a5800a286c1d1839d000e12c40e281c90186029400089c101e9029606987af1422106415180dd1382268c2b080f500c6089c40f85710f8a0292071c81f014903763d78456806b035401a40c3800a0e9c14f889b113a286c1d18a6d073a001c25881c50386071c3e887c90186109414789c1014a033415a846f01e9030e1d3889d0f921f4450880e1039a014c1e489a311ca0c6c4e08932814b2704135824f0bb902466a48d3305d100f607180f2801323ac2e5400780a6097400389e9053206fc30481b9014a259460d800b09ee001450d83bb184618742468453072636941d18d1f074e0a4c6b88273084234cc70a803d143a390464a82710122286c12e805306ea121400487c10d861692048c3b10b5a187c6c184930b860a2c23a80911a92178c6c58d9d0b1a089426e817d04da0b8c69d8d270c8a0eec611861d18aa317a048c7b30f72227201ec0011346239404840079836002c27b800514360eec611861d091a114c1c98da51a3e0a4c6b8825d00a609cc0df841903720a64699860912ca109c2108de5000e2874720802d13c6277464a82710186002c2468e151c820aa46fa8a1b072636941d1839d052635c402983750406315462f80dd1a8e352429782c30f6a251c01e840481bb06d42d68d8281870ec43a385ad0c3e04046c184930b86178c6c5828b00cf11dc6ce84870b1a012a016c965084e10846f280071c82287420c8c1b001613dc0028a1b0776308c30e848d08a60e4c6d283a3074e0a4c6b8802d076216b42308d830186259400283a714360e4c1d184f718360eec611861d0832109c2108de5000e00b42d68d830016123422983b108c2390450e8da5052635c43dc8d4908d20a2c23a848700ce170c2f18d8b1b3a163402540c3913a1ecc6a484690516019c23a85c3090e178c274804a80cf187c64a402d943a286c12e805306ea121400487c10d861692013c1b10095001e0028a1b07260e9c4d188e5012227940f280070f821462004c89d1422025c1a6806704b604dc0c5400793ca227444d87c90a31001600389e5143a286c12e872300a6009c168802d038e)) (q (ReplayFast.packedGroup 6 0xfec120803f02ce01b202cc059142501ae018812080b3286c5078419005600ec1d2805300b22844089803105420cd403580e7090a0782035c309090a0fec333804b08da270410a80ab06b611540ad4059805637d41c58d331c2a13dc1548d711436283c20d8d1f17020eec635835114222e5c0c685150c3a315464a81990c06317c00a861f0c8a107c2498d2701ba0c94207828b1aee3634074847f001a09b41f782231b4a08940be848f043603146fe8e4113ca301c02c400d805638540738e41001a0abc6d2809c801b283c018802b08323854202809d07be0f846d280b7045600341c8400980121012031c45106fa08ea02ccc1b043e185450d82931b0635c468f8b81141e0c54136817d093a0884216836f043901561ea85168097044c24281e100620a8201fca1b0526360c6b88e411bca121c62a8615083e34a40468d8b1b3a163470a84de802b31ac30a8c1b0645003650780b3072e0f8415080150216003201ac71d0e8e1b5c1e740338056000a013c29b09e9002e21a85210c3100261be8406800f01cc20f40038016286c2a28009143a000c3918053094a0abc4d98a13005a106416d8629035e001a005c009143a284c0018451055e12941ef83e107260c3c1bd8a10801319d400287230501000e0018a1d13ca270407a4003800a1c8c001800913d2082c1de80d10ce204941bf4009800622ac01f85450e46002446387c90fa2009c06889b3006a074c455803f01a207bc18c862706fe277400580b50c41009e00287230cce0e02004c003115600fc2a28723004e03444d9804b03a626cc3d787c50f8200cc404838305e60024509404b914200d64048125097e045411c817e80671f1406885c7032612fc08a838c804f001439186670701002e39184bf032600d449c82b90735000e002800313d2026a001c00306a231ac6b88a1b1b4a347c14980551836002c22d80330b4e10ac5cb84911846139c0cc83b108c2018c01388c10f921f546c18d3308d20a2c23a804b01a227944e0807c809739046f28487009616346ce8d8b0bc6170c16f8c7318aa317a013c06300060d4463580551836002c22d8d1f00662e5c2488c2309ce06641d884610856169c50d82930e4635c46d280591c82379464a861f09260a2c03581650a72158c0608d83054211d419784871a66009a035c2a91c2a2e5c2488c1b1846139c0cc80d9185e169c005845b1a3e37d45098c070212185c69986190c1e1e5c01780da80b30344002866713ca095c4e083f901c609ac40f87c10272016444e86d709a5018e001835118d6306c005845b1a3e00cc5cb84911846139c0cc83b108c2169c05f80050e46199c6b88da51bea1f5c70a8d331bca11a4154828b0502390464a861f00d60244037403380aa034401981190c42189c18c81ee8067284c0848d3303360014001803300c61c8c3338de5192a38547208a1b061235c46d285f309b612e404c82890be6301c0ff819905520a4c68f8df505e617ac3cc87970f6a27341af8d831a920da41b68c5503e9018e019805501a2000c00289c113ca199c4728107022e09ac031407d81c60fe2019c003000a1c8c33382811c8232541548de50fae34cc1a88c6b1bea284c603819b03fe066462a803280b302c44e081930da1015600287230cce0e02017c7c50f56064c2d64003800a000c4f4809a8007199c39180051436379400580031b060a4c6b88da51a3e32541408c551c2a390410b845304e2066c1708603064203742498d8b0516037a001c797011e01540018815109e20440c985a480070154509808f0f2e230450d83090e46014c08480a300b2000c50884c701b609542e5837507be0f8412d802f0966103404280c0805f035406b8a1b000a1c8c01782cd110a0ef202cca1b142601543cb8309000a1c8c075807d077a016447580b881d7286c07380550f2e121418483e711d602e2051c67101d50186018844080ab284c20c808f01a21e5c2428a1b06120014391805312ca258c4b087c5053a132409d842301460ab415982410966059413282d300aa213c40885370326170408a8541126e08b408780851422035c06a8079059a22041de405594360c24242841909920ab415984b305a61f140518965027609041328165038e070c21188c10e46014c44c84a3114206dc4ee88a700c21f14068872306a613b41eb82ed02b617dc02a408f800a1c8c333838080c3284412a811300c2135c04740338f76352422784531ae2347c3018c5f08c211a4145861f18e602442db803281d719cc2e381b681cf19d44f286108067349c69d8032800b199c002409398d6024a048c7bb0fae0242026c41f00990376693808c81a7347c69d831505c606b430a40cd9436351c17c82e7058216ac10340c78c320a6a061c6070b5903065088031011f035c04740b986a60bca052c42904a1028e4f281da8127379430b8d331ae2286c62a829b09ea349c0468477090e02e430a83151aee363407484ca806b033401a408d893212b203ac48f092d01ce62a861480df286c6b880fe80db09ac2ba406b8e4631541448c5f0b9a191431140438d861afc2d2403d9a3e2e5c0c28a11095a178c6938431086a1912015c3d5066500160028a12804712040114007894a00aa002c00703aa00144558545007a1ebc2248309099e27a416d89b3057900f600381d5000a) (ReplayFast.packedGroup 6 0x1240118011004a05f407083f103120e9c17782e3019a06ea03bc41900ed01ee50788ab0e4615142f889b30976074406781e9092a18ac3108119022a08e40fe402798aa009a03bc4a5055e0b2c22883df08b9008e18485bb004501d603a8a1d13ca00fa03ac109142501ce0aa82a102be0572036cd83094201a46c5406b9b0611ec23a8d8b052635bc06e4069894e141c2544067861a012c1458302803334cc6938d3b1b06124c2e1804b0516362c6f28d8308f6121c00c81fa80c737946998d831a4e012c69d8d8b0a3a11ec17184870033379400c80590c1a018a032cc6b1a66008417184310829018e1f9807480bf02542d0405d83aa0aea003cb810696087c30c8645141e0d446358a11172e14540038415056100866948d3b0839007e010801f05cd016605e80bf0b99006e06480cb0b99006600c801b05cd012e68f80dc8013002450e89e5007f28744e080f4800f001c69440399bca360c149863e806b37946c182931b16019a00ec3bf069500265098009003a283c0f581ed142200c401a401d803a002a01ac2a100c900760048035003a34cc5cb8b81141e0eec0c684e703320ec419082e1041a11f42298219061a284c27b8c0706a231ac50885151c2a112c68f802b1a4e37d469d850f18aa325415480e718360dbc20883151c8235e42548d8d08fe00e462a835118d638544d9834f06aa14246ce85cd04223664111822509bd00e66b88de5028d007601a80091b0634cc5cb8b81141e0eec0c684e703320ec419082e1041a11f42298219061a284c603835118d6284428a8e150896347c01583ef1a4e37d46d28d3b0a1e315464a82a908220c5420f84a91b1611fc250858d044a00e401f8de513ca00741ee403993660d5407285090b9a39042ff80c50a2605f201ac009046e34cc5cb8b81141e0eec0c684e703320ec419082e1041a11f42298219061a284c27b8c0706a231ac50885151a3e00ec20c805d005600e469381a10a3e34ec28781cb0bae14bc17184a9009605ec0738c1b08ee390401a85ff00b236941cc80b3055e03f202ccd791b1a367470a858d044a137a025ca130056017c0188e151b060fbc11785ed1b16369423b8d9d0b1a089402580e51c8213aa025ca1b007e12c4223845e807f3904136817d04360f0a01acc55023500be02b84fd0aad00765c08a0f06de087200ac28b01ba11dc24382d4801b26cc6a3800d05860852006c52f003a351c29d82c50a861b6c0cf40099426002400a8501001a074c2e08a0f083602f405f85cd1a6611a420c82530552284406c8c2f01ae347c02980e5006a00bc1a8841904a6283c50880311366059409182a103460162017c157015e181c01f89cb118216b4017896312c21fec1f7807b1142250c4548246807f347c5078a11192a2e041dd818d172e139c0cc8c1b086618640e7861f0b8610641298031001a01cc03540098012284a005c2a7014900260068b8107762e5c507818d09ce066450885150056106c68f84f7071610646998c95007e0d3c3fd89cb0f2e23041678c1b097a10cc0048063001636940e7861f0926170c03e88eb066a16b430285cd09ca32545c083bb172e283c0c684e70332284428a84330016073c30f802b001a039468f8b971702283c5088515180e01a46938d3b1c82385419883eb00820cdc1608c551ade351c6f2846501ba0b8c125403f941e284464a838b1a6600ec27b800d03a62e041dd8b97031a139c0cc80310a2a00ac6fa80e50cce0d4415489b30836347c0298d8307de369401f804b192a0e2c6998419077606645cb80e51c820d441548e15136611f405a8165014e14f415085cb06620fac60384350c5201dc0e3833705820fcc6b78d4700d9012e60d84330016073c30f84930b8601cc05785c700b100fe68f838b1a66283c5088c9517020eec5cb818d09ce066427b85150cce00fc0e7861f0b86106c24983ef1b4a00340e9802b01ca0aa44d980530096106401d8a110062059429e880903820a8404c85cb06620e242fd81af09e5012e60d806b015e171c0c38c07063e1ee403485691a92349c2728d3b009501f63cb89cb059e12f42f582970f761814122407b81a2064c25f829680b30e2c6998a0f142232545c083bb172e063427381990a2a306c219800b039e187c2e183ef1b4a13dc0188df51c82385460380691a4e143c69d804b04aa025c1ba83fd00fa01841508de51ade0c7403d805880fb12141f78da50076390470a823f03c214946b782151bca077a039ca0f07de369428a866713662e0406886f902ae301c0b385f700d208bc693850f1a76012c11883df05420584040406d9bca06d2035cc1b1a3e0e2c6998a0f142232545c083bb172e0634273819909ee145401f81cf0c3e170c20d849307de36940188df51c820d4470a805301a2055c603816700d208bc693850f1a76012c118825500c20adc1ba8de51ade02b4044805985ce0772025cc071c8238546358415081e12a4275403f8c32306c191400d80b2286c507800d0a02284450980610226172c120816700960fec03640158716284a006ca1306a231ac02c80d9185e035c5d580bd017e17346b88a1b141e106c68f8b8107760e2c0158d330a0211a460d8a11172e063414584330c3a186462a8c950332073c32280150c3e349c06e83151aee3634006847f07de01ac0098da50b96))) (q (q (ReplayFast.packedGroup 6 0xd444e58607172e16b449b8e150c2e25944b1804f0c321ebc0058c73092637941458c950b6e03740828d77000e15fc26981cc802b23a433880091436284c20c80010f2e23040738a1d13c627a44ee801b1396181c0578a110b5a24dc143870112ca2584027894700c213643d786d10a921f82004ca130832000446080e7143a1fec004842507aa0d1a004c001142610640738a1d0246007460381ff0002066c0cc8c1b0cce0d446fa834f0ff6284c20c803b09ee1e5c4608d3301ce390450e82a91a3e122c6d289e313d2277470a801b001200044608a1313d2272c33387fb08321e5c4748607015e17dc2d689370df2258426a894308b2092436b83ec8013192c45083b7029a22945c084ed043e18646f281cf192a187c62a819f09260a6c41c85b71ade349c00a8d3b001100762cb86070b5a259402787af03b1003e07881a2801731ac1a884c0801334cc5cb8a1105c609d421882fe8003002c0048a1300162794000803e8013039450d40018832007450880310016239433a89a313ca0174007836700a2025c12a800100c20024010811300320cd40d1801702e607ac02f80730051003e00f800f00162794015803e803f002c4f48001007d003e005801d001e28444f2841b172e12446fa8c6b192a360c5098c0709ee106401d818503320ec430f80230c321914186802d143635c4149828b08ea347c69380dd1b1636740178d331bca268c154803f0426123c1f78c55003e3694069858d031215b40be8dfd1bd238346fc8e09064e0a5407b86131c2a0bea017ca13001e0e2a016c0e50015003e00589e9000200fa006ca1d09660554233817305a2080436f82ec8017002c0068179143a0f54240801d1422095404b8031005a287400583d5084a0cc450e849b093e0074509800b09020f545088031001a025c12a81790832009c01d85d90cce09fc15684b304021b7c0cf80850a8a003c18e81d5087a01cc28683f70a5608dc2ab80f903920e8416182c7070e289c08182830141003e0188a1d055a12cc24d849f083200ec1ea838500f2027c120800f07ee14ac11b855701f20e842c5402d94360c2418381130966055410083850cce003c36f82d107ee0bb41e9808500ad003664a8c0703fe2e5c0c28199142613dc50e800b084a01543338419004e008c30c81cf0c3e007420d8645061a0d4463583d51422315430a841f1a5212642878de5007636947208d831c2a042413f8d33056201b4034858d1b1615b423d83ab090e0f0c0be8189001a347c2ff402793d2094a012c7af04fd008e5cb8c1b0c2d008620b8182803f199c2eb85e70a1100260198008803700cc004401982260e94120827902a9002e0118da5180e07fc5cb8185033237d47208c951b06002c50d8d71052637941548e1508363154301861f00ce0b82005c01f004636945cb801d1422145464a841b0016006c62a8d1f183634cc60381ff030a0664301861f0b86124c62f8e15055237941a88df5142613dc7208a1d0c2e0a6c2db8d270032143c69d8d6f004a00e45c0806908ca008200dc01d1426008c00f800b14220d446d28c0703fe2e5c0c2819909ee390464a8027005a073c30f8e151a3e349c00d401f803e286c1498d71055237941a880231b4a301c0ff847d172e06140cc84531bea284c27b8e41192a360c01381cf0c3e08640168e1500cd007e01a801d1422347c2be83510046369460381ff172e06140cc8a1309ee390464a8027039e187c0168d271c2a006e20d84931a66170c2878d3b1426106401d82a91bca37d40358063090e35bc24781d71c1a37f42b6858d00da0b8c6a38d490036016400f8489005e07f201aca1302122872016cc07172e061462a8c5f192a0c4c2db4027830a186460d86168047007450883ef1439007600e8a1d13ca00fa00ec3bb08fa306c611801d0332114c03a8d33141e1c8c64a8a13180e13dc10f8619039e187c10c8d1f0832170c2498023143635bc455805b0a8a0a2c01685f1006a27942be89e313ba390470a8253052237d46f289b3004e36940f984c3067100d6011807b1435009e2be8a13112a0af411d40238776306c611801d0332284c27b8c07043e18640e7847d08a6325430f82191a3e124c03a8d330b86283c01189e50afa009c693850f1a76379415480251bca0a4c6c183bb184600740cc84f7043e18640e7847d08a6187c10c80270832094c6fa8e151c8235c40338da500ee2842012c2a9142615f420c82531bea38544f28e410e46360c2a289b303e600b431481c30a5e07ec6d280771421008e1498d8316fe0eec60d8c23003a066450984f7180e087c30c81cf08fa114c64a861f0432347c249807b1ae20a2c23a82a91bca01d469985c30832283c391866703a2166c04d874f1422008c00089a311ca270470a82bf00ee37d46d28487091e009435286bf052e134c01a831f01c21eb41884035812e1afc24282bf04ba0c24038835d0f32010c1438965088a021c1808046804b2e5c5088d711a3e34cc6c18645007a349c6c58d3b1b3a01942c681890c71008e507809b04ba28441498d830776306c611801d0332284c27b8c07043e18640e7847d08a6325430f82191a3e124c03d8d71051611d41548de5061201d469984191c820cfc693804b1a76362c6ce82131c2a01dc6d280350b1a019c24f856d1bea0f0c2128481006e) (ReplayFast.packedGroup 5 0x173400540158002039c50e4003941e00ac001400b89f2002a006ca13001a042450a400b8bc61134005400d800228744df8a1913ca03d2005c017002a121c2c6848f0b92003400c800b01ee04340d54007800e2852010ca1d04ed007e00088c10f2e16b432880da8003285c50a800114310076008848c8037031c27a40178526005a008c3bb0022285200cce0d0a21003670a800c802f11cc23b400f8c3e102c00740139396004a00ac2930b31004e4a385e8802300441a54007800e2862008c52107d1003e68f8492801b3904217400b9c820d62004c965009d001e5088001000e0fbc09f40078002039c50e80070212284a003c00101ce284c004800b001e28440038a130002039c50e800b142200c40048a1b003205dc1fb81eb02da00ec20c8017022609542418179004e0f5400a8667084a0e943cb88c103e2153c0dd80530396063c3f085d705e2138c10480830116160c02b800c800f284c2128419143a138470a8d331a3e32546038027004613dc5cb81850c3219146938d3b1ae207fc0cc81cf0c3e31ac0088c1b0916124c14585c306a20f5400a849b093e286c1d2803b0bb200044608e411b4a160c0e680071aee004c0ba81bb18aa071c066861502f60132009c8c1143a160c156866714360e94120816100fe03ec50e8a1b00fe0ef412e8301002610fc02240158f5e09fa007c00101ce0fd450e400b801235c450d8a13083213dc60380010f2e23040738e41143a0aa46d28df500162844007857d150a005464a8c0703fe066c0cc8c1b0cce0d4450d8d1f091636943d785c7081238542b1850312ca2e040428293043e315419f80570c32180c14d8d27077a187c17584990a1e010c5cb8092802b008c00a8d1f0916325460381ff0336066450984f70c32073c30f8493051615f401887971a660aa412a8113003205cc0f581bd002e01cc0e5833f1bca175c69380dd0a5e34ec1718d771c2a041200ace151a66347c64a819b142613dc603857d004618643228d271a7635c40ff8199039e187c06e848b09260a2c24d849f1836286c20c803b0bb200046d281cd000e35dc6f28104801f00040738a1d0012286c0058a110062066c60d8df5142610646998e410552369400780611bca32545cb8d711a3e122c60381ff03320ec430f8493051631ac70a8a1309ee185c30c86451a4e0374037831518aa1852003c6670b36325400382e3013622bc6a38d4905fa1d3c0c080ba801f00043cb88c101ce287400d800f066a1f62005cdf5001235c450d8c0703fe284c20c84f700021e5c0738e41143a0aa468f848b1b4a059c33888e91836066c0cc8015142200c400c8c6b0762)) (q (ReplayFast.packedGroup 3 0xc50c8a0f021a026c002800d0002158c5428a1311821e5c0078001000604342528a0f1432026c509841912c200243d781cd001622bc45383e4801f1f6401280010f2e283c054801f097e02e2005ca0f000628643338a15021a026c002874f0b3600044e5800d118212943cb851b039a053445788a709a628a44d4884b0795000e00580030002039c50c400b802a2862001ca19142a283c1a980010ac6325460d801d00223154301861f001a003c50984f70832230469982530006301c10f801b041a002c3d785c70012030a005cdf50552379420c80010f2e34cc50787d909a20cd411d88eb1b4a0edc0098d1f1ae2) (q (ReplayFast.packedGroup 1 0x1c00080210002000c50d8a0f0ff622ac460840308b2283c0018a1b000222ac3fd84f11426010416d40038002000c0868005143a23940d94005942a) (ReplayFast.packedGroup 0 0x142e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008009000008050004400000000000810008020000410040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008009000008050004400000000000810008020000410040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008009000008050004400000000000810008020000410040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 58, 77, 87, 100, 107, 154, 158, 172, 174, 183, 204, 207, 219, 229, 231, 234] 0x4a008009000008050004400000000000810008020000410040000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

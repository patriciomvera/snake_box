import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0x10a16d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x104159) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e460881)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11d88a)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x10a169) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639471863)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4d88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045f8bd)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e861) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x10218428821) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1922a444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39833) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be36c4d85b)) (.fork (leaf 0x102175) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10a177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5b036)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x2022043f861) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181c7)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238460881)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742d84d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4b88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f478881)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2344580d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b839) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232463889)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e80c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x109159) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10d1c7)) (.fork (leaf 0x101163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c460881)) (.fork (leaf 0x1171a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa25449815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4d81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47c881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x73066)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232463889)) (.fork (leaf 0xd219c31847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x11e23445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4d897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xc21742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc05792f0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x104151) (leaf 0x1de39c578a7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45282d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x101153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e2844f897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e478881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c428831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x104147) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438861) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b232462889)) (.fork (leaf 0xee1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e88c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c15fc91b16d2245215ec8fb15d102c605880db02650aee352869a833b13540ce42b9816602e433a42b79e32056c78d42b3826e20ec47d42b192d20932157ce451cb50ab675781571d610a8e79d82a285571ee457242a795ce13541a842a5918a233c1f9415d82ba3d12151c15d1e850a864ef89dd15f10a7e2978b3d0a490a5e4eb8aea852719d45b28676851b1aac09b428795ce13541a942838ec21a6a13ecaa904f90a06398873515f1057679f815d1e8109fe3bd8779026509f636287ae84db233413642738d7e04ca136c8cb026506860d0826b909e2baa060c0c1026d09a637f8ae08227044c57442678ee22bb212dc52915d90956488810f122d094e361813284a32b8c3608720849f212c488424d92322e2448b41c5838a2b8a125c997133204ca122c96112ce2be211fc555155e2b9210fc921043d08e620783f5045b0e1c1c481308227044c47b821f924a04da10ecae30e562ddc392421b916222d4099411395d223cc08988f684330d6c1b08134842f3d847b8417982f236ea10ac1791b71084e0bc8db6841f05e46da420d82f236ca0b1c163199d082e0b18ccc8413058c665420782c63322102c163198d059e0b38cc083e7059c65f41f182ce32f20f3c1671975078e0b38cb882d305a465141e182d232820efc169193d076e0b48c9c839705a464d41c1831a310a0dfc18d188106f60c68c3e8353063461e41a782de30820bac175182106960ba8c0e82ef05dc601418f82ee30020b5cbf3031e05ac5f241a3831e2f820d0cadb05d9067e56b82d0828b2b5c0a2419d95c6135c575819b8d761ca20ccc72f0d521c120cbc6830d0a2be20cac83d13c226b20c9c83d13c221a20c8cdcf109e37420bccdaf000236c20b9c8a511522be20b8c1c115c505b651c8ae300ae2b9a0b4cc97029232620b3ccb5196e05860b086c915d50586571816115ca1b2c5754165994a2ca465341639986055466240f581ea31b2005c00b18fa31b40b2800b0316063463e81631866310c62a800b18fe31746334165988e2c8c624416398da30a458d8c2a801706440b3818d188a062c61b8179184e05d460b817302ca05a40b6817102c6002c7b78f6d174d002e0058bb482c7058c5e1417182e22f320b6c16d17b505a60b48bea82cb05945fd417382e630220b3c18d031605bc0ba817718b2316c6248c43186630d46158c231822300c0c9816b02ce2f8c5f28bdf17a602345e8419397e619645f7419198ba31aa0c7c18f179e04ec5e8418f82ce2f4a0c6cc3902a230ea0c5c16f02f230920b7c18b031a05bc0b5816717ea2fdc5f78be317ca2f7c5e9808b17a106360bb8c04831705d4609417982f205dc0b98c0682f305d460a417797fa000c5ff41759816051c606417382ca05bc5fc416582d205945f4416982da05a45ec416d82e205b45e5417182e205cc7b68f6b174905ce0058bb282e3058c5e0416f82ca05ac5f3416582d205945eb416982da05a45e4416d82da05bc7b58f69174505be0058bb082db058c5df416b82ca059c5ea416582d205945e3416982d205ac7b48f67174105ae0058bae82d3058c5de416782ca2f140b381691eca3d8c5ce416980162eaa0b3c163177105960b281671ece3d945cf416780162eb20b2cbbb02c72b6c5db400b95ae2ea2004c00916c2002a0afc00916be002a0aec00916ba002a0adc00916b6002a0abc00916aa002a003c0091686002a002c0051612001a0aac005160e001a0a8c005160a001a001c0051606001a000c0011602000a0a4c00115fe000a0a3c00115fa000a09dc00115f6000a09bcadd15b22bd209acadb15ae2bca099cad915ba2bc2098cad715b62bba097c00b15aa0022096c00b15a60022095c00b15a20022094c00b15920022093cab70015047e524800a823b219c003411990ca001a08bc863000d044e42f800682232174003410f90b6001a086c859000d04264138002820f209400141058dce001a081c6e5000d0406371800681ff1b8400340fd8dbe001a07dc6dd000d03e636d800681ef1b6400340f38dae001a076c6d5000d039e34c800281b71a4c00140d98d22000a060c633000d02fe3188006817b18bc00340bb8c5a001a05cc62b000d02de3138006816b189400340b38c46001a058c5f9000502be2f88006815b17bc00340ab8bda001a054c5eb000d029e2f48006814b179c00340a38bca001a050c5e3000d02762f080068133177c00340958b86000a049c5c1000502462df8002811b16f4001408b8b76000a041c0070b720012040c0070b6e001203fc0070b6a001203ec0070b66001203dc0070b62001203cc0070b5e001203bc0030b5a000203ac0030b560002039c0030b520002038c0030b4e0002037c0030b4a0002036c0030b460002035c591001101a62b6800880cf15a4004406589d20022031c2fb0009018617a800480bf0bcc002405d857a000202dc2b7000101461558008809b05c4002404782de0012022c1670009010e098800080830304002403b817a001201cc0bb000900b605c8004805702dc002402981660012013c0af000900960408000804701f4000402180f6000200fc061000900760028025000d006e0028023000d00660028021000d005e002801d000d0056002801b000d004e00080170005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xdb475442ad855a3ad21c6ce0f06ef06446fd420f9b9a083a104cdcb0411081e6e3820686eb370c0f84191841a0dd41bb8dc10322374a1bbc3771bc10dd61ba8dee82f336440bc41e79b1e079a0edcd8b03b50de66c381a8841b105c10683791b0a0e346cb437986f2369220bcd6f082b356c206cd45081734bc204cd1f080f34241bdccf5040b072c67041e3990e068a0e5c35906f608140f18ca9190a072a1bdccd119a50d6663783519896317a0c7cbdf031d085e5ee818e8383085c0e083511ead07060e08f5e842f085c1ac83511ea90d660e08f5c856f0adc78b83591e190ade15b8f20869f0d3c78a83591e150d3e15b8f1e86930d241b68eac86930ab475c4215842a0db47554215855a3ada109c21306da3a9a109c2ad1d65083e10782130322376a109c3771bd1083e1ba8df68413082410781911bb1083e1bb8de684130dd46fa4207840e08240c88dd684130ddc6f2420786ea37ca0f8c1f1040e06446ea420786ee378a0f8c3751be105e60bc81f1071a367a0f8c3791b59079e10a81e7071a36720f3c3791b55076e10981db071a366a0edc3791b5106a610781a9071a36620d4c3791b4d06960d28209019632b40f841a599a2335a0d1c1a3040e079c0ed8caa8347334466a418f83520d241a781a5031e068c1bd4403807e2b7a09cc149030e056409c4401828e181c3024345828e182c302430195c61cbc1a24085828e022404240c592da24f41fc409f828e031404f80848577052415d41b386022bb2004c009158d06660cc8ae0832700140c941b195c206c459381b287e32bb42968b530a51030e0a880c287df1c9457143ed8a5a2bb21f5c52515d90fa62978aec87cf1edc57243e58f662b921f0c7b515c90f7e3d88ae4800f001c40f43dd8e522b8a1edc70715c10f5e000883082b7056c52643d593b62baa1e9c9d515d50f460028868879f274c57543cd93b22baa0afc15f0b150f2e0a88636879323e457443c791ea2ba2160c00105810f1647b8ae88787000c2f943c182ae25da1dfc14902710ef60aa86e88777051c04240f181e22b7a074c0e915bd03ae0758ade81df03bc56f402f827600ba0bdc15502f50ee60ad84f08387070c57141b7836e2b820d6c1ad15c10ede0d98ae0836b06d457043b582921a6a15ac0070569095e12b8ae487671c0c57043b18e0a2b821d7c6ff15c10eb60af8ac086af0d5c573434d869a2b9a1d5ca6b15d90ea60048ac6874f298c576439b94ca2bb218cc52715d9077e0a38604837b00242c9417794560c0c4d4403f807e174457040cb83be032c6458c8d1906320462e8adf022a31b46388c6102ee311c0688c48819706f4636839b15be31746308177188e032c62441af835e2b8206ac319064204c2069c0d501a604c21d2c41312a60fda1d1cd050e6e341a0cdcae30e5e066a1d0ca39073f282c5c58a0286f70dec5f841bd837a31d21aac3551e690e761aa8f32873706f463b434f869e30721a4c34918590e66574884112be23ca1cac39515d50e5e5748413108223ea1cacf0f14763c421b1ce2106c6388a1c9cd570f8a35621c8ce73124e39d21c7c74503da04dc0028134871b36544088d92870b35946b38d571ab2352c5a08d4287071ebc572438187e62c7c1fe437f90161f8a0e4c1c915c50df6491891f15f10d4e26a818109590a7e43985cb112506fe2138429034f187c337418d853e2bb20c5cae30d8a0b5a0b7c0f505b905a657080f5051206ba0b3c0a5015a22420b2c5dd02c70d4c57341438276171207ac1430d622b8206bce2106e6388a005c16506fa058c0b38175196605a40df81a7001605bc0c5818d1926320464a8c4718ba03d46238c811832035c56f40f5984230d407a8c491906191c61540f5988630c46208c5718ce03d463c41a7834e314462e8c64837f31740df8c6718f6002c64a437d99a2336a0b2ccef19da0df466e816519bd0df60ba8caf03e6082c0f0ccd119b105d60f0837d037a31ec0ba81bf18d10df664881bd18ea31b46478c83164a32020dec17518ba31920bbc16b189905d60b581a718a505ae0de837d06fe05d40bb837b02d50dfe1a78c1e86fb0d24617437b95ce0dec5f785dd17d90dee5718bef00b22fb21bccda1000e368a1bbcddd000a377a1bacae71bd60c7c6f6436d9d4625b475243599e0e28b478243559e620c0c79743519ea2057c7a941c19eb200247ad41bf834e315c0e08349031630ca0d3c1bf06a20d3c0d34351869230c21a7cc1915be025c60d419183222baa1a4cc290c4230aa1a3c15102690d1635d8726867f25744ad8af8867b09440994335935a2e1c4d7433391e22ba20f7c1ef15ed03ce57182d701e61c92197caed14c62e3c535425984b22b9218ac52b15d90c3e405866e860f26144c38132860b1c045704303950214f457641f783ea07dc098430194fa25ec53642ff95c206045708141039e06d217ec25f028208aa17dc44d089604c217cc4b1096a2bda17bcae712da0d5a17ac8a3115a04da179cae911ee2e1c47c40b58ce602d433742ed91e62ba2175c26102690b9e14887e485cb3ba44f28eea85c724e449d813685c32ba409b8607043e23e216ec225162608a216bc72115c500c60188ade85ab1ca45b2872685a71aac4d941c79656071a168c993132204ca165c35115cd0b266858d20858f355c1328d58858b)) (q (ReplayFast.packedGroup 6 0x5d628a8cf315c62b8466f81d702ea33ec687441b899e111a109c517099e084a156c4cf05590dee28a841a86eb13441ba420789a2081a0c7c515031e0dec6bb420989a2082221ac4d10869069628a81a48a8f14540ba41cb831e14540e540cb8a2a032a0c8c18f0a2a13440c843598a2a063c1ac41a9831e145426881a91c7908360c785150419108e0c7851506f635c21a8c515031e0d42102c515031e08120f1c515031e078a0b5c515031e05aa1aac515031e0d546a644198016108a1cac39508310ade1ca82b6869f0e541a7436d872a0db2227c517089d112628b8448842b133c10a4349899e3a541a445458a2e3b022a1c5171d8515061638d64878b0f1c5c183c48a7f2b841ed8b71060914f66ab827b1ab10c4e51c8aea861b0c3418981308a77185c48a453781ea1abc115453392f611bc4d7452f907e04da296c18f0a2a08141648351074633ca1aec35d06be2bda077c09705d903ae56f80eb162603ba295c5d30b8e050a294c08f04c208aa293ce0d15ce38bc718852586c638546fc8e008a3738ac71683631bf2102a289c15d073a0a8c28940c592da03141fe80cd0645085e403876f042d14464f28aea883b0bdc135400b8a2a107428d8cf10a321444005451b834a002a28cc1d719b9145e75d847b1d79145665280f5194d063e0c78ade8a273d3c0e0451182ea032a287c5d908f9012e1d18cde8063012c018802e822b320c08a8c808a1314241e644c189822b8a286c053011b00cc017408b811a022c337450b8cea0274337404980620124017426995c228ac35782688a1304441e745058cfe19f457c44fb86d204d20cccae10e5e1aa40cc8b6307b5021e04d808689f31cbc09b44f79dba3bb20f2cd0503ca341a27ac3a319e607c210bc619070505ae62e816a831f085c01f818e89e7380470a44f19a0a1d3468341d79a0a075c68344ef843e0afc126884909db185409b44eb95c61aec1e6810307b913a64928615122d139e7658edc899b133457144cb95c6062c36284ca89cb25ac4b28af889c334b469a44d99336136226fcd570fa63562171ce7305c639d207bc3e101ee0e0a26ec2bd017a0bb226dc8411432128226cc83507ad0c5e18e83170261135e682873d1a0d13466de88431b7d133e74b845d1d3113363628a390316132e05083dc824b1ab44f189a682432b943df81248237320c640811b024204d2264ce6b1cfd021e04383ba85d301540bf42c185d20b02262c21f122d130e1d780a70761130651c818a8977109c1c044b9814602b433843f987f22d241fa44ab9a6a352a12ac8951706225a060c61f122e095406086748953183447e44a38b9604ca250c9a901fe26c224fc5c90285127633c8b690ce50ace50c88410153224c054889a82272ba4089821f0c1a0aca24dca1912f211d224cc61b03bd125e2eb83ef015619ca24acae50d8a187c554838288eb11bc23a447188e22b92249cae9151e0e62247c7f50fd9123606680cf02610f9e0a18132824b1af41f34123824a048c57b448b94fa2bb418181f9062912260ff81fd0645121e0c18130890b2be41508a231359120e401880f0541120605a8673015a11ba23fc6f90dea0cd223ec5cb028511ee4ca8aea88f304fc0bec17d077d11de05b80bf0ce91166574884108b111d64d889af107a1ab409b447392fa25fc09944718c261f04155c2ab16f20f820fbc13103ee04e2237c9e113c604da236c6110801071e57181c7038911ae50d8a0e88c30c44067846085370a5414d8af688d3200c3f987e682ff00cc067817f005d119e4038ae48403080c100813088cb073c0e9813488c72bb453e89830735118601a8189005d117e31c81de88bb257c574432386460c94098445b93162634099445995d2254c17644579d923b7a109cebf1d36084a217ce771d11105e7278e68882b393c731440d9c4e38f20c8c1911c21102e6fe8e1086f337f470b437586f20dd2204cd5d1ae1101e6ae8d76871f34c46a3438d9a6235321a8c3511a41072e0e58cfc86ef338c67e420d839633da0f8cce319ed06a60d4838d1c5106a60c883771c2506460c881a903e208346e24191832237fa0d4c38f0352105c6c4438f86f610546b9437b86b210346af435986aa102c6a4435586aa1024699435586a2101c6914351840a0dec68642058396081467c41cb83c6072c67242a98e7a07a41c7428392fe052436086a705050536154814c85e310bc17842db8ac20b6a177c5870abd068e2c382ee82d705ac63881a306b232220f1c16b03c60d4463942b7856e0d5220cc41906a911567728ef688a73b9c77a44519dca3bd2227cec51da911267628ed2888f3a4c1a444459ce23a12221ce6f1d0911067388e82887f39bc741443d9c8a397221dce1d1c6510e670f8e32886f387c71a4435841e38220bccd7d02f110ce6bf8178886335546b4442b9aa635a2214cd551ad5108e6948d3c8017002c68c441d8016345a0b5c41d02d6313a20ecc4b18c507067a481c084173d1c0e041f39e923d320f0cf471e99032e0658d00834b032c67f400b8196002c6814175834a339a065c41d03c2082c0f980cb02ea32c220ec1a519d5106e0d28ce883833d2c0e0415d9e7a05721aacf2b06a90e76793839c856f3c0c15b44199e020ada1a7ceff069d0db677e834e86933a841a442159d3e0852156ce9d055a) (ReplayFast.packedGroup 6 0x25b44b483808c9b212415f464b90820cca29dc9250a7519264bc846a8c8f04dc23780fb066918fe11f83d48c7733c431d8ae284b3098c12c463b841a18ea2edc8b30bb518ee164804b0ae1146e7068ae71c06385428d463792d60ea2176c84105d917fe41f85fe8c6b175c09b460f8e7a1d1409b460b9aae09dc6ac4605827e0efa04ec09d01560fba2fbc151026d1366459884b09b10f4e73d83d2873b187c554802a85470e7415145718c0a17dc2b8452d8c0a17dc296440d8c1610320c7c5f70c0a063a21ec60b08790abe30582ae839717dc0e541918bee18140c843598bee18141ac420d8bee0832211c5f70c0a108a1a8c5f70c0a0d42102c5f7040905ae2fb816a8593181416443558c0a17dc1aa44198c0a1062005c605001634a469f415d8c1e0572151c60f054518ce3058e408c631814693462f8c0a3492316c60b1c850fa657683e9167e0c62315c3f516420ff2314caeb0d76278c14b40d381a60fca0d4c6050c1617dc70681a88a27183c15b85128c4f0b1c6a040e783f2119c3f140db81b6039c4d446259ac634b41c746238ba6127a203c40703b5184e50c89831409184618188411361183e5758f3715563ce2305cae91c6e22dc71c45539aa20e1213dc55315cd02b60b380ad1716226213bc27b04ee04d2302cd1b03f634722a0cae51a86353c2a041fb8ee607ec5724603881e0fea300c5571dc117fe4f089b0890f061424344f788120dd21e9c34f008213da08cc9e10a950436086811907a5047669682c71a6a158a087c10f023a0f4a294c2890a5117f621380c907ed0fee21380c907f517ee1c583f28bf32b9c26a831b0699045608a85f7988e034462444c39a6e352c26145f58a8a38622f9c86d10e604ca2f8ca19136117be3b08763026509c610c827106b90a5e14b8b89079917b607a89a88bd702ec17945e9830e062411645e7884210141fb45e5830a060c11645e38d560cd224acae510261252268c1db1ac235d20edc4d103b50dd6268837483cf13440f3443389a210ca0bcc4d102f106462688190835313440d445e190160fba2efce1b0a4d13866b283850726138205ec0bd11d2239405445dd8bbe2e4c2ee45699a0a1d5468344c3858e35821d8c4c30ad20ec20afc53902bd177e47588e9134d177647588e9135102ce49280b3122d13ee40986c50f75035e7108e2301ae13ea2edca7d022d17561ed85d196c60ec22e6c7f30ff62be22e3c005026d171610f85a10c2e09322e1c61b0cdd14ce2ec85328b8311bc42483d48b7f2b9c10c828684c7098c12e8af68b7b004c007822c8b77238c2c6435795ce0d5c587816289ef3b2c27b45b99c420bd471144d19b060a446c040cb89a2032c2db8cfa8197032c68945b79a0a341c6798b3919e1138e2718ae68b6b1abc42085b3934e2e4c4d445b18d021a1c09b45af95c200fc14481b6803f007c0db45ad8c3e142a0f1cae10fea078a063c185018d16ae31c863d026507465738057084e0d32061c1d503a22bda01cc98304fe29ba015c911171a244a013c02b0072009c06141e995c205040f481b48b532b8439786ab0761169e4b4896d07ed169657586c514720f3a2d1c16d02e1168610f81371092246a2cfc5db06991676295846e8aa3176c165453395c6204c0c5452f94fa11bc29985510d5614ba218c8070fc510a621884291aae35646a78d43168235022a1c95311762532093c9a9024e26b2241ce211156388a227c0ad014619da224c48309010d261a4844e840f0d2422441db83b6081a0d2c1a51a2513460658d14889f150c22742ad8a863b42107c2ad1cee3a32104c20909a2083c70545898412381a2a2c2091c090ab61568544842b3a4410a44e395d628e42718ae285230a4456f450d80f61622275c4eb15d5031e063850c89b321b426c459b8ec6182422f43c5878a2ba210bc21715c9067e421819e859f210c56b82ce859b210c56b82cc86ef0dec1bb45598eba15622ccc87710ea04ca2cbc8411432224a2cac31b15cd164e57682fb0631164674782148b1f2b8c51c80f28b1b22d430d824c8b1722cc576458988de1ab44d545878d4e0ed2284c509026d161654683ac8b07212426681368ab318242ac4579884e0ffa2b9c403075d03460688ade8837106c2244571840a0d4416481d719e115be1c88ae880b301642ee8ae2804f009c01482268adb39ec020c5451d160ab201dc56b0fc500e601c8041044d00ae015803b044d13e639984f88ad71dbc3b681328ad3040c09b442f9c42388c1b8c37115cd084e21782128acf21fc711431f863e2b9a016c223005a08a22b2cae51a820e4c2b1cd4b1ac1045656f8c5d02290bae12f82ea8ac31aac4d4455f95c61cbc35c83dc8abb2b9428580f7018109f613e8ae48ab3231c30e81de870b359c1c28d411a9506ce54e81b2837304fc0dc45578a863b3a0d7cae1030606ba2aac771154229ba1c1c8070705154e02b82a687a72bac1ea8b7707a5154653e897b0a95025e04b8ade835f2b8425b81ae8a9b1d945418a6e8a9726ac5b889b08a2f1dc454f8a6e835f00f40d74515827a097c16e43d790960f5a267c13f0512088a223c2910445045e4bd8a9d14dd02a644d80a9022e04da0f6cd051a0e07a40f68134809b088c026822683c72b843578a1b075d016602c8ae6822b05ac0f1811518d9095e408880504ad))) (q (q (ReplayFast.packedGroup 6 0x3344bc854b13ca178c4d48b8d116222d407a86a5026607dc02d82c303b22b940498091016a19cc23780ab00060c1417582910a6e025c441833283b314ac23781510c2a19bc015871b0b7e0d74138815303b1178e27480d115ca210c16989a90006142c07a86a50c3607dc00082c302660bac29580910ba619cc0558305052214dc44180ee83b307640bd45a5915e17722ccc46f0bc603020aac891015e0eca04dc31b0b02103c1ff8aeb03fe02241dd8621115e0ac448f89230b4a1b844b681470c821354572809b02aa200c40784850dba16644a641558cde142c237821f0a9605542458219047e1c822ccc6a50b311b764aa88e30db912162428a29090a2a244d447218e3600aa082c0f9020a0f7a36ec2a10a9519ee73586a10db915462a8847c86af28ac237869b0b9e19ec051889084c3248451588430c2226b40b786ab05c2097c13080030a160d5c09a469b93ba277c34d42238dc614b2026c04d028a088a38fc2890356088a337c05900ae19ba38eca8f0dd91c6e135816288cf07ec0fc84670fc5158e02f806305ed12ce69a856305150d4e25b8352883f12cc20f44f586ee1a7c27a862e8e33076415a471785220ec238ac807034d0d5e02f806306ad1c2e3858ade81a7109c0694711830e04c2387c1f715c9118602a84608e1b17e413d805b00ca1c34167470b8e1622cc2ee432d90860cb4054470b91661c2c5728a7d0aab260c2aa470b8e16147c50f83870712210c53e8983135203d40fb813b15d6136436b470b863616041c088b312da2bac54e84e9108629f44bd85db14561dec3bc82d30b422bac4bd88b313fe1c2a386c4bd05b612fa324c48d047116862f9864885a7168423782d28e17136436585ab0a550e7e439839e86832b9455483408dbb151436e470793c603f419a470595ca2aa443985f30ad60d02155c2ab15c91c0e717843c8d1313dc1c986888a6714cc57146d19082224a154c4df0a7a0aa2359c0d702a216e20e0cae71c1a0d8c359415d82ba07022eec6410da107ae0f582b489272a3c24983970f36177232cca8f0cb10ce625b803d0671196630686588153137405482bc878b249430383c4842b39ec10a4701944227744d846ff827e04e22bcc0c90af10b5e571880b05ad150e4b685428dfb162470c46fb806e06c233ec67d026d1be624681f9026208b4042823706291bde0fc844d05f608b404f44a9924a12a2379c2a115f228844d6418b95c620142ec818a8de3060c30240ff945a12dc4d889a901fe02a21e6c46f08e60f32377c97d0cbd0bd617a88908ddb04cc23986a713511ba641c83d684170c0c53e831883c3078410546e78206269a372c34501d11b8e64185b119011b8618485788dbf05ac0f846dd9c321b6e71786308d5334b469a838d0d511b6668281eb1a0d1b0e1bc86331c1a102a344cd2d06b213dc31383748c5b2d9c1e44435924a2462138c27104de0d72154c2a91a0910ce682860f1a0d039e06881fb01cd0826219820882f305e410441f382f210d20aec15d03e507860ae81e0887b18b421e46318c5a395a0d2c1a50c61032e065863083cf35ec0f3462f9a2218ba2cac95312da257c2ca83fc85db0bb457446698cd22bb2308ca2d0c2117862f08ae28a1b01fc286429792fe1a22056c29715d5029605280ac8acb1db44bf86c30575051607a81448987130c2b242d185a21b2a30ec805098109f6572876f0c3a201413e43418d860e0a19dc33b06820e0204fc089013d1b1e6418c810d8e046a367caeb15521b3a364c0f50da91ade181839887072b9430f8382878322941e040d98d6e2bac09b846f032a036414b46b795d6278c35b82968d2b201c2854423839e050434a437588460dd2301c309081e180c32acb530bf9193e32a880f0c9e0df412644c38d92130a1dbc21f08de0edc09b46d784fe176a0edc137000a0baa0c7c18f03b51b5650c884113511b4e44c8b8b11211b464b486828d9f13ac2c146cd858200aa365c5f30cbe04ca32dc2c90719169603f865a85af176416b43d195d62aa442589910b490ede424883f07a106d60da8b0b076d05d60ba862e8c6738b431946c98d92358219cc40f067110c62d58430873f0b441cf46c98726350a204c40906e91b1e00285b08d7b06dc07a89a888131a4c20446898eb61a2235ac30915cd1ace70a869c8d63201c356c0d10fc51aa62b282c71ac11a8e01b81b68d4335e40f345119dd21444775469f9a1e18ba154c2a91a0d1a7671586328d37065c237469983e20b2214ac295056908961128b27044d1a5e1648d368d2b054c0bd469385920e3a241ce211c46120c4538af88d23380c70a468f9cce1a3671586331ca5146e28d863285db29f4176468b908217c2312cd051a0e07b40a8860e8acb34dc6a085651a9618922b6ce670ad90a2e6ba81da82bf0a2c0af450989d61422344c6c30b0d19964208a190cc91a1e547849a8d0b18541264035806a00ba20fc28f083e057a341c95310de2532304c22d07e502f62078a19151e124c1cb86090be602f2340c1330b37186c2cd440d8b5617cc32f41a990160dfc5be87e6832306440d4840d0ce30d8c6fc454d931e2a742a646698a9214d41f646658d5a26ca330c40b0819197e41a83d68b072bac5548ae30b06169232ec0b5026d196e03c821f0c2a0ac232cc9250789194e41f89b28ca3) (ReplayFast.packedGroup 6 0x8b20a2c9a90a96158438089df0b9a051406887e680bf06341c0896d084a109c210802b1092212c2d5850b0e2a19d4337805f0e36076410d85cb0126095444988d5059a0b64177826106e2210c29a853902460a1c23781570ab50a1e4bc854a84c30fa418c81fb049303dc1f0824388ee04da0abc15102ad076630f850b155213a4060846f0d56269c181820b07d207ec2ae41cd80ca12f20a2ca2b10860fdc1d28399065a0a7c43680b10b561fba069c3470761018e55485650c3e201c015824f04d616ac0e8814480bb28ac18d85811552159430f8807108611ec02e844d091a0b3c16f814d00c60e0406983f912da104c015884b0b561c540a2821b0b96058e0498892828b187c2858aa909d21662031c44d08f628ac18d85811552159430f88070a3a13fc1c585e9045a011c2da8561009a17f41fb896d049e17142d5850a80bf017c0318162808f04ec554861f151e01341fb896d049a093c47581330b5615ac24c40039d8e169418d85810722397c743870b1e4a210c5728d43058e07e46b680031bf2076423d805d089a2bac76b848d05ca392416782df029a011c27f85e9045a0154018817f19ba151c065800b085607cc0a28a8f1a5a013469c85fd1a9e31b46b2816b0d4213d42a2811d051638042ef8e1b0c6210dc73582af088a39fc20d859108a2155c7708ef1056e0784151834f1dda3b7476580411cf6399c72986c309ee0e3c111816f05d6017c0318286828b0c6c01880551456210c2da89a902de0bac02f8063050d011e00181d900ba16942c0844d091a0b3c16f814d06362bac23d8ae503f21c2c42184d50702034c1fc896d0826011c4088b6d1006202c40781cd06620c0c547848b094e013409886f901120eec16e822504920dcc0a241cd95d61134246847b145607e42c0831b0926098414d40478b4a0c6c2c081d9089a0174069848d07f2104c2088381084a25b400182cf05be05342f38aeb08f628ac57281f90e16210c26a83ad051e0c0c547848b0a92129c248829f009a086c09886f90d4a02241dd82dd044a089c4d682430492051414289e5008e2bdc0e6834307710eb62d2831b0b020764226805d01a612341fc8413070225b400182cf05be0534575847b14562b940fc870b1086124c1308a2b108626a408c8561065a137435281370b9e224425c861b0be5088e66e8a2b032a26b44f18c5d04450dce02381c886632e3451589a90a960ccc3528097043604ec2e58131112622441dd80930c4219dc22780b908dd0ca62e7844f11210a3e4588a2b1352152c352821b0b56172c449889101261202130c303091608fc27484a7009a1be4098816f011206544d682250e2e089a026c05502fe00bc07180e500990766575870b15ca07e40018a2b1086076440888031016203c1308389070e0e2c2f4897905ea0c0c5478a8515120fc411f8305135a12144f189dd12b6259448f84ef0c9e0f02130ca2b03f2160410589790be21b54380829b13be1a9410d833f053d076657281f90b02000c515831b108613540ec8389070e0e2c2f482cf095a25e416c82db034612fc130896d0ac609641818a8f03420bdc1a68065009e0154175822d0dfe145425e8135051e009a130c5a50b020c6c0ec8389070e25e426a85e9095a0e2c3858ae503f2000c421832906062a3c1f8823f09d2071c03980750b1a18e430d88e3122209ac0e880ab04c10ca618d897909aa12b451588430daa158407a86a503ee04ec02a817f0d96163431c861b043e142c21385fd08221c32182c4d501ea05bc0fb823500aa05c217ac979145617c438089df067e0af448f837d0b9a0eb214dc7010a96277c19f8a2b057a247c1be85cd0759009e047802684b30c6c51586d50ac203d409c81f7091a015401783a5054e100c26e82f4838f0c6c4bc85e9071628ac26a82590276033c02a817f005e1b2c20186a50766065427c81c70c8d09664bc838b070e0e24515822d03ee052407a82d10be626b431e859c838f1d540e341d992f2000c51585a50b022b940fc820b0e160fa429c831b07021084213896d031a153c11f8669108613544d481190a96158435280711162086c2d585cb0156054430a80b5005619bc33a80930b6209540ab826b02c5055e031837106e60bac57b829b026a0a1438c40ab812211ba038c4ef012201d403886ca812316ac285861b026617cc295400395d6169418d846100b6000c4078803102213542c08a1b083e2b940fc870b108602441c48387071617a411681f7095a056407a8979095e049c24289a902ae259448f8303049a0fc4310854f04b102462d2860318da05ac1bd80cb06361604230805b06a6337427a8d3b0a82350c57282c7001610ac6b686a10412000c4058cf303e22db438581f91c92135450d83631d8e0e4472f8e871e4a210c0c68381041608fc4b689791352152c2b086af0d4a34b408e828b0b1210e4157843f0836024476b82e508a22b941638d431d8e0e4472f856905920e3c27b8e030bbe18c47358e7f0b22155c7708ef1056e0784151834f1dda3b7476580411cf6399c0e08e52812311bc2778615043600ac19488730e36016423e405b8b02017422686488007160418d84d5000617a419884ac800713542d2831b0b02286c301835315ca1c2c0fc866908c2103c20f8843031a0e041fc820b047e153c4b68aeb01a2)) (q (ReplayFast.packedGroup 6 0x10ac0f982e51d8e242c4e089b71c1a0ed45078e19086e0abc21f841b08a202141638c6d02d60dec0658d2d1a72353c6b286a10a8a002c21581f31c1a386421b82af087e106c22887df18ba072c069811d051638042938e150c6239ac73f85910aae3b847788513069e3bb476e8ecb008239ec7338e530d3a10bc2b386b304c6108c1d74085810a203c401880b090633cc7178cfb0c62034c735811d1cfe0a2c2c88e010aae3854770869d039902164ee86370cea1f9c193835680e300ac310861500be04dc17d85cf05d20552027c04f108228ac02d86a50daa0cd4544848b047e13bc2e78891015e028c4528709010a1122027c2d10232186c2c68329043d011e4208a2b00b61594023838b045a018c09d896d05a21dbc052404794560e041fc896d0826058c031400995d60024213805d019217ec26a85e912f22104515842701920e9414f8389070e0acc02389790aca201c08c817f05a1011e57281f90212046416880750dae011c4b589650cda09643f38303150a2a243f985cd07da0a84518863e808f186c0fc884112f200ac11f83f106060962004caeb12f2011c5728aeb108201c41c581090232013c2348a7d153a0bd4407896b146e0022027caeb00e20e2c2f4804715ca042408c8389070e07e4420819f1456013c4b6896b12ca09641818a8515120fb413b823f0fc61f9c3f985cd023e0a840d18a3110e621b437583d50162056c480887b0791013e57584d5008e2b9403881090bd212b41c4838707162104515805b03f2067c0278aeb008e2b940388109071607e44208091154a08fc4da83f10b420c0c03a83c505ea200c055409195d627744ef804715ca01c4084838b108228ac02d84ef09d2173c0e380750c72186c048844f101e200c19f8890809f0cd42a5861104ea0fb40b789ff0be608fc11880ad07aa186c27783050e26013a0bfc76f0fc5046631c840c821317a41c58a2b108201cc0bf86a5038e1fec3f98335024e249430a89dd09ca0932038caeb108228ac02d804715ca07e41c0820b12da04644d4854b0d4a01c445988b1116a086c0c685ab047e16842f989b70a5613b40154071945621040fc820b13521a9402d80710bb62a7426c877b04fe13bc2d585f30a5501c60fc8a2b1082082c4d486a500b6063411f8071101e200c17a404795d615941968979100e28ac420800309aa011c4208a2b00b62aa42b2838b00c625b4052876f0be61b2c31e852b08fa0a342cf826b059d011e1c0820b008e25b44d4839d00c603d4160828f0272257c1974047908228ac02d88070c3e2aa41c0820b12da152c1ce80631382042402383de865f12341fa40a5900e187c55486b1074a0a7c168863908020a342e780a51122028c33c432d83f610c4458886d0ddd09c635589e30669076e0ed816e8347121454281a2820f041c13842f784d60bda0dec54f085a06f2193c67f0b990b7e4be86e885b71ccc1d942d38b9a0f6a167caa90a750ace13581d085372104169428d843e193409b423d951e08f2143c31b08c208e20b1c8b1108228ac40385650c3e086c2d5808b02c61c5213ccae50ad60e0a0bfc387029212340bf42779022200c40583050de5047e42087f3023e1bcc1d280f50272123213ac1f910820c0c1f8823f09d213bc0e385bb0565047e4208893113611fc37a811f024e2be20bfc1490d4a08b402a817f0ae600ba130c46f135e17fc1464249870208e44b686cd091908f651585b4816b19cc05a869a804f0bac0138134846b08d411e822884832a7419741dd848208ec16e41d983ba04d2001c00303562baa0e6cef11ca6144c73383d2836701043478e7a83572bb445981b28347152c4ef8484833f286c54786af0b6505c632185588227044c10f862c82af05841c1414d84361a020a2c1890e2104460b0871302e1041e13c8275026901362f483890716113428e84ff05f62bac249804c81a713d428c869e810b27743f987dd0fbe0aec4e089b912360ea41be406587be0f945bf8ae480bf07fc042405d863612ea02dc6ab13c626b2001cadf00062baa027c5cf0972142c12a81070b55011e4d4854b0d4a04442d5850b0485000e00185a50636160438584d5008e118402d8a1b009e0e1c1c585e9095a25e4193806305ee158c0cf82d903460682027ca1b0c06103c55485650c3e201c421838107f225b4068802b0a161c540ec88490436024c02781fb03f20922027c9790416152c4db846a808f000c2d2831b0b022aa42b2861f100e1c2c42184d51456017402f85a500060174515831b0b0213541c3838b0bd20b3c25682db12f212fc031896d008e07f4246822d07ee01540bf8411039a0a9a023c8430e16169418d8581000601741c382cf05b2068c26a8a2b071625e4031896d12ca158c4b580470b020c6c1c3838912f213542f484ad071628ac0fc825906062a3c54283f1034208ec1a6816f05ba013c02a8195135a12140d5822d0fe61454069404785b612fc16f814d0aca201c0a2831b0b021354515838b070e25e4031896b12ca25b42f484ad1552159430f880706062a3c542804700ca055c07a816f077e06840b0834d07be013c13b415781a225e440384850fe61f9a032ca8f060628ac4bc806312da2aa42b2861f07ee0e94208829f05a218e43b7834509321c7c47584bd057e019420e404786060e2c1c3848d008e) (q (ReplayFast.packedGroup 6 0x28e40cd40b1800608c457040a9822a063a04fc52d0ae22b8204acaab15d50176040807f0dc500e616384df15c900865758a9d004222cc57584d914fa00e2010c8b30a3e160404a802110e20172010c4a5004102564598ae70636008443888b315ce0c6c0108093012a147c290844d0896123409d82fb01520eec310884108f629f4575858107f20fcc2f3823908ba10444b684dd153a19dc04f8ae11456059c515829a80bb017457340a991661134225848d14fa147c2c08097073211641fc8ae680432104575847b00420f5c36b40218a3e1484226844b091a03fc2c0847b01522b8412f845d05da025c1dd8411080a0084322896912990086010809f92da147c290844d089612341dd862114fa2bac280847b0a2e2b9404f81c115c6045c5738181016213542128263045e08cc0ea81c88153210453e8a2b0ac202a412f40ff889a112c246851f0b0222cc12f840f08ba210413b845d108229f426e8aeb04ea112c570848708ba210453e84dd08f60e5c57080ff007e05a213bca191125097e1fa864104bd09d651585cf0a5d05a60b486d484bf0fd42a183fe84b304cc2ec83e6834b069468280cb0a8e337c66e8b371a0d092e5758ae5155a156a124c86d0e09007e00f8ae08153103c05440bd817a2ba2089c11315d102b61a880ac84832a3c332423f92fa056a118c30b06a508a6188833884470f1457442038cb22ba20fbc8b10cbd07b6459854c83cf2bb41d58b91073507965368aec83c70c7417440c78642031a0ecc8b50b35006600e801901cd034e0698aec83a32a145448af8839f21040bb418f8c76063a0e6ca1b04c105ee12f81cf02f5071e2bf842507f90716040807d15d628e42e041c18bb218f418741b583022b820d5cae7063613540e8401f88ca04d400f81c4834322bc2ee419f83f2098c114411f823e281a0c7ccf115c62b8466e83a30d3105fe48b82f71229058e11f8aa107d5056e41b83d6815b02b4145415592d2093a0a5c00315cd05161b2826281ab1bec09a404d81aa013201bca2d006d009e14482eb004e050416e411f97322812011cd350a82354427040218042008c1f940ad822a0dec67d869f1a6e0d5426180ac813f080c04f403795c2074c01b86bc8153257c054411d88da04da08ccd4306e904460da8ae082132b8414081090b9a1742084cae105020b4a083c41315bd039e6828d0703da2b841d18ae303ca0762069c771074d02c60fd8765044902b608a837b19f61a7c0f882c90d5234b41ac818f0c4e101a055c5cf0a7d029624384b70959026e07b84c480070c6c001409195da092c12040858b02017203ac21b05a1018e16580610699016e40881108007000c0d58aea80ab0abc21f400380062b7a023c575083d0106352897f135100261ad8361020d000e004846109aa21045158055000611ec225844d05f62bac246822d010a25a4031809a80070154515884100121184207858100061354575805b028e01b403a861b0dae011c052858100120d4c66e8547019613544208aeb033e34b469c805b00da01d436b80470c0631b40b584f51a6a35441c2863908ce39247438f25028e002c21482e500aa118420783911cbe0d8c763820b070e17a42568979066e02445728d43058e07dc08e8d6d1dae03d40f3828b044608242c4838f087213dc1578e03087e177c20d863108a239ac73f85910aae3b847788513069e3bb476e8ecb008239ec73381c11ca50296052814512f212b44d4833701ea024438740a580260e1c124823f0319024630d809080b7011c57584d50b0201540048461014a02ac05680b10012015457580ad09aa11842c080a501560e1c1c0896d00b502c60428149030e12b402d82d10be60cac4b6855080b728ac420897900b626a42a586a505a217cc2d0852b136a13ba056c58101a218f4143847302920462055c581145621041818a7d04160fc42f4822d047e12b40a485f312f20b44195805b0232172c0a1852b043e016438d82be814b16040fe80e7050d024631c88070ede0b9c35686e4810b1604246828680e3142c0604055945621040048461081e160445a838b116622bc5c683f50702034407380cd12da0bec2c9820b031a08fc575897902ee17c435285f30436168429589b704c21854489400995be00240d58aea809f0bac1b5826280131604004404d818e04c2004c009008f22bc2ee4009801206ac575400994561354004844b089a1234023842700ba17f4026814b05e2074413d80610341011e636816b06f6032c0058009089611342468e491dae2bac4208a2b08f6016c17283911cbe3a1c6fc8ec709aa129c0238ae51a860b1c0fc8d6d085607cc027851f09fe08b4792805505d200bc66e840309ea078c69d8541023a34b4350828b0a8a38042ef8e1b0c6210dc73582af088a39fc20d859108a2155c7708ef10a260d3c7768edd1d96010473d8e671ca61b0c27b838f044605bc12f86b30d3a383470a404f89aa2bac004847b089a112c246804715ca2104515805b07020fe44b68413053e013c4208a2b0012112c226848d07f2104c14f8411070210944b684d515d611ec0238ae51a8639242f38ed700b60e4472f8e871166086c79286a50daa065419a8a8f1512122c11f80711bf235b41638c6d02d60dec0658d2d1a72353c6b286a10a8a2794515805b0d4a065437181270016) (ReplayFast.packedGroup 6 0x16e02d81f915d6016c5748ae5100e0cfc14b897903f62a3c062861f024228640fb82ab075616ac3c082ec8133028c04c88908273006436340b18cf639fa02dcae915d6016c0584117863e0e92062c5d3076102c6547897914321b5435383b10126281202dcaeb15be2ba402d80b115cd016e56f8ae900b605c40628ae6816302640518841151e045c1de80b1089611340b4848d078a0c5c36940b1816228642d9833703ee1a9c0ad41179082254c08b40c595d60ef418d80c510822a3c23d844b089a05a428685f10782087c237895f0c1a061a062c31b10822a3c50c85b3024a25e424d81f704f603d4353821f0c1a080c30a85ab02720f4c19988b712ba256c062829a82e32ba44a98841151e22bc254868715d5045e0518099143221bc44e405b95d22b9c0da84d515ca1d644208a8f15d62b7c02c8aa900b6104c0518099022e0ef418d817108f6112c22681690be2123417889c1070505c642080b114320cdc14b81f702b7024c0a6411790822a3c4a98171022e11ec0ad8a19078d104e3438aea878f1bb4049889c822f02c44378a19022d016e57287590c2e1f0402d433781460f1a197c181066d0c26184832e881b196c1ed412d825a394a1d3ccfb074d04865728aa90241056e43588c302b50f7e6a183df15c907364bc81cc8817392c36d440990821c72203c6fd07c90e16700838487bf1a5c1ef44058d2e196a1d8c1d900e90e161c283b0880735b41ed43f592fe161a1f9c8b314dd0fb65728d43058e10221f2c6db0a4a0e3a1f0c2c709650f7e6a583db858e1342055cae1145616a427c80ab026d0f5e117828c835319040d443d58be6165a1b2c3651a5a008a1e9c427019217f42fd810705e50ece57084f9026e173c1d9419995c21fd40cc43cd820e0fda1bcce0306f10f1e04c8896878b0c4420783c18b020cba1dfc8070b590ef600181e315c10cde25b833681af035c57343b989fa140c1c043b5822a0c9c66f439399e20e4a0eac1d50d250ec61c78e0d1c290ebe35085f480b70f8402d8064875b0f345754115822a1a7c31785b703e10c261848ae6875704dc23786528753196c268828b058e0e6a1d3c69f0a3205aa1bbc6930a320dda1b7c615086908ce5708a2b0465013e027836f05d5051635082a6809f051402742338b9608ca194c32907790e6e6a0869282d705ac34f862f0b6e1b7a1c9c36719f618bc1938cdf0dbd0ce61ba869719be0e8c19c8cdc86431064190412982522b8a169c87305a5072e1b381ca871f38c4318438d9c6210f2185c58906150e162c48e1a86fb1514185428b9ac60a2a0d2c1a51a710dee0d28d3a8017069400540cb819634ea04fc09f07190dde04f838e86eb027c69b4115822a0dda1b9c11506f505ae0b5837686d72b8c037807700e628e419e401f803e2b8a1a3ca2b06d502860508aea818b24f406242598b5609620b6ca3902d9061e1a38ae8827b061c09e412b861204aa198c1830661096e12d8aec86e318643b7845e82b307d40ac41f790da07da16fc8b105bd044e2e7888d1112044a1b5c6af08de210454789b2850f13e4143423395c21fd4119432188520c840bc436782d60dea174cae51a860b1c174436595ca35041c982e886b3187c55484fa84ef0694696800b1a7210a20dac003036904661ac811883871754570416d82da138c57181c3166209da050cae304a21b041ee80a10a1102ce05983c8800f2004003436183fa133a08cc689023109b631e863906c204cc136823e86c32ba403b863d0dad0d5e1ab8ae286b70c4411c4357947209421aac9b913650d4e41c8ae886a303d404b8791088d0d362d58694868f2a3c32542c591620b120a7caed11662a840f2413d827a053c22683be868b1764405849c867f2b943ac880708e10ce60eb8ae2820703ec0818334825f233c576412d8c663834205412b881e15e2094c4eb092e04da003c12f025a04ac09487310b9a001a062c107018a2b7a19bc3110b0212b2198c44d0c090cb63bc837e865728ac13843298f9e099457242a79c1a2b9c185843b0ce215120d5c3670289018657381ab0636109c02b8061054d0c9e5718cf107460a4a190c0230d4108fe436823e862f041c1fc425b862a2d6412d40a981520e3a187ca39141d0c2e21b8e0d1c310c1635f827885ef109c06482f683e304540f842f7862e078c30442f5863e21bc25d8ae6852733ec34f40e9881e0cba05fcae9057a257c07440b7816e02fc14942f187e625b41ce42ed900e1fa2174cd4f1ac9069e40981a685cf341468387410e8e2be20eac56903a902d62ec80b485bb29f4345419392f211bc09b883d0be1043e10f8685026d04365758849021e04340c942d38c46126a168c8730c4508d6302813f04690b26040807d093503de57288070c3e03da15fcae30d760b5a0acc15908f109d613a8aea854318a4571429f844e08ac18186c8853717fc4d884a10542200c285867d0ce90a3e5738e0d01ae10ea143c6af0e110a064378a19023d09ee552880f146e18da0e4c1c915d909de27185a284eb28e43144269810201f40418aa90519097e57087f504d108ce35783ae8077201401d422f95c6175c399821c83ef26440fb41e783f20b720aac61f155205520eac4f10bee039a0e4c98314fe079a0c7c311014905a6226822c822f254c36840e9878e025c07440ff95c6))))) (q (q (q (ReplayFast.packedGroup 6 0x109c2fe8085018e0ee41cc8523045a025c0f684ce81d72bac54e8ae912f603ac226829b02b205845718a3905ae0f3c42586d681d72b7c144831b15d2210453e88b315d625ec136823f0b7a08b424681ad03c6057c0198ae300b2202c51c849d0c5216c407580f0847f2bac2c08adf06362ba4136865105ba2bac11f82d085bb2ba44598aeb153a13a44bd846f05b90b4657582d10dad06a60d48ade85ff031c116425586fe0cb412a877b00e909fe2d585c30265083e56f800d002203341ad418184fe2bb200bc4f3002d04165748e490722083a07ec2fd0269019657188050d720414032810101fa0f744fb89a682bf0614067808c81ab12d40af403788ca0a240c080370512060417f80d4875f2aa457543a783422ba217cc0f5143216ca043c0cd010e08b408a8ae8844f016c1448aed0b02089c2c982fb074d089e57680890712033402f8227046e096a059c21f016604da0c4caed13060622088cae10186044200bcd2d002d044617c81108753010409940a998da02a216dc06f05b5026e30f834d0ad6026a194c2b906650956439850e822f095408b889084b317cc12c4305871622bc1fc407795ca01dc182425989460962192c61f0b8a093c1a64279923e259412640fb881e03e635a85a6802f1a3400b831c81db03ec25089fd05aa03e407689a684e72b9430f81e5038209ca010c5350a9214c4010831484a7286c13841db88de09c40ed8334843b2b94554825304f10796572861f038209e2079ca3901e506b650c85fe833b11bc27c81370d760ca2035c953062d01a6571873301320872028c05100d201ac57b418995da2a84069416b89c6067202dc05b15bd01c61fe862b12da01c2083c16b15c633c41d181e480930c940c4804881d703ac08380ee807f00fc5708289035a16ba1d3c15904590e5638380648197180406541d580fa28ac0ea41a980b606a4571430f9c1a0a5a143c3390a4a0c3a0dec57b09a606f20d6cb330359032e14384e70195027657185d7013a1272120c287019709041ca401999be016c67881f1074e0e0c5708ae31ada00641d780ca842b085472f8e66872b08d40ae412b8b0204aa18ec691025a19c434642f1863a0b8e5718a3902760e5404642db81160f52102c16105a907d6571880b07ad065e2828196833b2b8c30783ef033a18d206bc0d7099101ee724838509e6392457484c905e201ec17141e58dbe0e320adc15b15c107562e781f48033072c0ea801909ae1b1a0cdc9790409056e2e782da82732b8c51c819a815308346368693027202a20a0c5f303c904860a08134802f053c090801702b5002e1bd800a874f0d541bd439b86ce0dea1c6c40505170f6c14543799ada100c145c39b0515005e0a780170c150dde5718a390a650c0650c83c0818b3b1c062841b06010b5616a8ae286e709d409b412d86f204b2184c39106110c062648591013d066e1808b650335027e76382e5013d0d3e18381e084833bb41a741e18ad6090204fc45103c1012e696804b013d0d561b9835507050d9e1c98367074d0d3e779834e850f3bc4143436d9de20db219fcecb08ad0abe77c82ae856f3be415b43318e060cc219cc703087d0c3e1c6843e86130e3422041d583aa154a0e5c6970aa506460c88ae68097072c025409181222bb215dc40f061107964bc81e481cf039c57640a986ee02a20e5c1cb06710a8645785fa8483090409941ef9a0a341c36c81ee834f17640d341cb83960e0a120c6bf0575079650c830e8283054c0a0411595da2a744bd8a7d11660792065c373022a032c0ea85530d420e1436d833f015908fe465823e840b278c120417b90e628120a0c14102f503ee07d86e681af035c36d40a389c61354150409184fe024204fcd2d19ba045469a8ae1013e0814268853d1a5a0ea4268803901450f062f9811e876b016403143b19ca60fb428d43ab8db60f940a780170c1613421cac05906790cfe0a781210c49039e53e80e685533b3419f404b85520e54206804b013d0e9619b845505ca3b621cac3db055335046a58ae509a20aa41d4438386e60ed21bac37b0a8107863008ef903c1065e0cb813686ab0d5408a436d9df20db20aac8c302a90c36207830d07fd083e20a820e86ab1464149407b9cce01ec34641cb82d614640e541e1855e3bc40f0836d0469083e73d820e855b0ab4229433f855a3b8a19bc55708a50cc6735844285e339ac740400b801610a215bcf2307290a8e79182a2855f3c941ca42879e4a0ada11acf250545077e04b81de8393072457441f58fea0a1a0d5c1f50469013e0d5804e827b07f409e409f83aa027a14dc1fd06610a5e2038ae683ab04541ba41878fee28742c2405b95d6016c0c38ae9151e25e450c81f7108221cc2f7814d00e61a9c1fa8355073d072e0e5869e830f2bac02d897914322812092c65507f50316157844080b7016c2c080c480b707545748a8f03b221045758a19024a25e40fb805b04f61bb431e8873093e0b4c10f860d0c2a080c0c388b712b625742ca829a83ab2ba44208a8f01922bac5738a190b6607dc35381d9034216ac03a82d3039324943068203030e22dc18b41718b9209620adc1d509ed028e27885690145053e00e801b01ad01ee03c807b0b71048604080830b71005e00a801701ad039e22d814e80b7016c062caed0eca0722051c5c701cd) (ReplayFast.packedGroup 6 0x397c1c8804f18da0d9c01180d30d423b1c1728565031e3b5c37e8133083603ec300859109920a5c724404f83a62b8c02d81f909c62b9c56f80570192109c14c82b30596013c06f810b0c4228dc5188ae903be1a9419a89b5005619b44b286630b9a1f9a047c86f012235b404f85770afa0e7c2718e0d15ce3a1c439831f03a62b8c02d8d2d008e2ba456f81750046034c3508e5f072203143018057084e37e41658e490bea015410e8adf03a62b8c02d8ae105122ba40fc8299009e00ec0b681230b22054c04780d6818b2ba41c88e5f10de35b40e9804715c6016c696817500461a840698ae103ae337c7068e8719e631b436f840506f21bf409980c50992164401dcec705ca106c19b803b06da180476b40c5852e3922048c87301222ba204fcae703a62b8c02d8d2d008e33cc5748adf12f20a0450c830102f63a1c08f8e0d018a0bd46368e5f06ce0e4408a80231ada034c3508ed7013e15940c78e490311027e0e9804715c6016c6968cf306ce008c1408ae9022a35b435080d3072238347438ec715c2337c0eb86df071a1bf4099841b013e164426482971c9103160e98cf301ce06041aa81d3008e2b8c02d8d2d004605247068ae915be08b46b68e5f1c92078c06986a107222b842b2818f052e3b5c062418195d2060423141df92f22ba44ef8a850d15075608080f083a725e41d041c783f2022406683890776089411b823a81c320141ee40df95d22b7c09280e101be048a0dec38f1c9106ce11e8aea817f2ba409b821f107602fa0d3c33906620e4420541a3874e3a1a0c7cae51a860f820c5c6b30ade06ca0c4c2970189061e30e8ae282fb2ba445789690d05058e5708289027e06ba0afc28903a61a8a0aec25d0529035656f841101a9017e56f80cd00bd045e06781e305e100de08b8ade802b2b8400a8036817b02f456f415792ba061a03cc07903a900ee01d82af056d05564a983cc816702cc57440f381e62b8a054c0a915bd0516182858a82871bdc56f407780de01da099c28715cd04be15082a515d904ae0b182dc81ab15d406a411d853a06f2075c1f901d619a2080c31d15cd039e1c5812e81a7008c1908144807f00fc1c3826715d2026c231403f81a6009604d8adf15d6187c574827904d212340a480e701a2047404d8adf15d6187c5748279091a052407380d10202009456f80cf05f6026c5738ae904d22aa430f80e701a20f8c1ec812b00da2b9c0a48adf15d20b3c1358377000613542fc85f315c2167c0a18479027e06ec01f412b825601b40a480030be62b8450c862308f207b44bc813702c20e52095cae31472062a080c12b02020b3c425856b026504061348ae31472040208ec1f7023a04ac036814906010476571811d0d8a28e416b856a82671004099412b8292016c0fb80750ad604ac176410195c61b14554861f100e0f742658137020213ec3b783ac82570a4413d8aa90c3e0dc40ef8123108228644bc812b060613fc10887011362277c2e68ae102fa05640ab412b899e0d4457087f30345048e4bc829e823b201c57183590d8a28e40c583dd099a04cc080811c809733c4571820d009503ee22882af06da00ee01d815c81cf034c1c38adf03fa1232069c09b031103060fe822c81370e2c09740719552093a033cae9116e019c188880700e205a4575815f03c60164260407188f60794069406784622b8c188840f074e17f430f8ae9116e019c0388147019a083c07d81c101cd01c6007823115c620141888131014a05242718aeb07a2062c4bc81330d9e181c1b84067916e0e1c14d82d0801f0e9c2078311001a003c0af80cf014a0d2c1fb406599e62b8c02d8276808f33cc571805b1a5a069201dc2a301d608d2004c0eb15da2b9c09585810622063c57080090896113417d8aeb01d2051c2b281550c8225a409981a715c6000c574400995da2b9c095818f15c2160402388070622103c57483eb0632082c001809500ce2b8c328861f018207041af803b038e0fe4015835d0012034450d82850cea048c032824715d60ad436285650e6e086c19282d5138e09c2032cae30c3e07044038077043601c404d835300c9089e0758226819703ac06542dd95422bb2120c0eb04810abe07582ae813f03ac04f40c581d6031212dc0eb04b50b462aa8aec853729f4576426d81d60fa212ac0eb0b250636075818c847f03ac1f8423b81d60c520f5c0eb07d507965508aec82cb03ac18c403b95da2b840018ae30b02194430f81c10c822bac570800300750306570800315c60254328861f03820304320803b15d503060018ae30ca2187c0e0880707f20ff401580d104d606fc1df816509c62bac2af85650436030201dcae302aa00ea0c7caed0b02011c573812b100e0c4420783a70512083c0e383f907fa0bec2c980d112da10841188ae907d614d41d7861f037e19d4571802b04d607942c083a70622103c1fe896d0256187c1188ae303820fe4068820f0676063c000803a83cb059427184c715d62bdc09186c51096079416a823b048e07aa0f6c44d02b106b630a827881d703ac50c8aeb131e2ba40bd861310da1b5a0bfc615124a05fa078ce5f072215b2075cae901d62b943b88aa114fa260c1f940eb81d62b840788ae315d62ba4136825481e303ac5748ae100062b9a075cae715d22b7c53e88b3074e2bac2c0831b01d6)) (q (ReplayFast.packedGroup 6 0x7dc047406780220184571880b15d2026c0028aeb00ce01c46b6814f003a15bc0098e8700c2006c2888e0d15ce397c0048df9002239246368cf10726002c0f9828f00aa34b457580050736008c35085f50db613242c8834915c6019c4058ae901362e24046836f013a25e41b9407189d225e40fb8129014216aa033ca3915c50046575806115c62b7c5738013010a0c6c2c0838112da01c40098adf15ce0c6c2c0838112da018457180850022187c0e0801d003635b40048df919e231b41c9800b03e60a3c1cd8e5f1c1a1444743856f029e2ba4724839d00aa212c2b5835900ae34b4033805e811f2b8c141880b00ae16ac2ec800f01e61972038cae504fa2aa430f827315d222c40384067804602c202fcae3101616441a4808d12f209d405b858280af0a0c0a6401183f2004c2c08adf15ce053c00e801b1ada00246fc806119e202146368393001607cc1478e0d06ea1a842fa80571dae397c2888ae31d0e15bc00880cf011e2ba472486db099216441a4845100ce2a3c1058d2d08f63b1c02f40118126160456f80d1019a0bec12a830300222ba2049cae91c92024c00d85111dae004c2c08adf15ce397c00e856f029e38340048df91ada01840428c6d072633c41ba86a10bea1b6c264800b03e60a3c02b8e870b220d242288ae3151e082c696847b1d8e017a049c067011f004c56f8ae71cbe00742b7814f1c1a00246fc8d6d00c20214636839319e20dd435085f51c921b6c264801b001607cc14780571d0e16441a48ae90a22023631e863908e6317476b845118da2b8c6b68adf1d8e032c13a81f71432062c3638409009613ca02fc18f04ea017c06540678026160456f8ae700c2021418d8ae910820c5c571880b070225b4002801108f628e413a809d026e087c19440118b0207ac04a80091082004c2c08adf15ce053c00e801b1ada37e40308cf1010a31b41c9800b03e60a3c70683750d4217d402b8ed715c6202c18d838112da397c2888e870ade00147638e4908361b6c22884c90b22032c4bc8a3904ea07dc50c818b0252027410f84f30c2a16340c781c10dda34b2007cae3101628e404e40098026160456f8ae71cbe3834288806119e22b8c743801d0ade35b4207860318da0e4c1cd800f1a5a2ba401180d30d4200441fc80cf15d63b5c03381f9058e00247638e491a86063c02a8297083613242288591019625e413a80f10d8e040404784f680cf2b7c572849503f60022008caeb0a22004c2c08adf15ce397c2b78d6d00c2180c636839319e20e6c0078d2d00461a847248e0d00ce08b40b1838702d20304571801119ba041c14b84c901a60154743859106923b5c22886df0746026c574880b081e00144bc8275007a03e401283ed020203c476380ca811704040ee83ec8023058c57183130021019e56f8ae900c22b8c57380130c06202c2c0840f063604ec06785a700ce1794046805915d607dc1b5827e80cf0184570806702722baa033c0130b022b7c5738e5f003a15bc6b680610c0631b41c98cf10736003c69680230d4239247068cdd15c2041c14b84c901a60154743859106922b8c1d1831b081e033c2d3809b15d2202c28880050d8e00f476c845118ba3b1c08c804383aa032a01ec22f021d003e0308ae315d20764007813b15d22bac1418074801f003c5748ae700262b7c0ec809b04060e1c0308ae310161604107831b000a08b40b4814900ce12dc01e85e5014a2bac0fb8259036213540b5400f811601845718ae700262b7c4058581001e07ec00e801b0432103c18d83f901a2123c3f68ae1052208a416180e9008606ba045c06115c62b9c0098adf0c06202c2c0820f081e0c6c1fc865101a2033c12a830315d60a0c57481d912f209ec0ab868b016a01d2033cae915c208cc12f81990436044a007c0e700ce14741c381fb0b022b7c0078aeb04021252033cae104be0664089406195be016c57480130b022b9c18d8003036a2b8406a82891082078c03081f903da089c11683030a6a2bac1c082f9084a108408880c304ba05740db80dd00d9018656f8ae715d2000c57081e3036a135418d80130b022b940338ae915ce2b94403861f12da0184337863d0c720314575406195d2210450c8aeb12da018457288070c3e2b9c26a831b00360074048839d0ede1db4135884b0e3616ac2df821d06d206fc049808b112d019e1c08063070e00940b4822d0182019c0aa814908f204fc5758161037616bc554821707a903161ce884b0439004e320817c8023004c0088ae3051212dc01e848703721bc439b8204802f34b41c68016813f112c26a8003065e2b82048cae50c3e201c1ce834115520aac425884901ee16ac1a6824280fb01f4570815b01560a4429b406d84422cf4115405f89e6062a01dc03b15d5013e116805f026100ee57481f700da0a04743803b0b2239246b6804f03a6011c571805b1a5a027c01186a115d2383414b83911cbe1322047cc5d015101b6027808f03a62ba47068ae700ca011c1748d6d0d4205e415386fd012213cc6fc836300ad013e0e98ae3009e35b4036807300b634b404f818f0ad610c204fccf306a902460de8308811f013c036856b00e610c202bce5f034d013e0278a19023d013e048809f073e17cc439808f043a21bc6b685770afa383474389fb17160c7c0e98ae300b634b40238cf315d2) (q (ReplayFast.packedGroup 6 0xa6570803d035a25ac084401f803e2b9a00cc2a91d8e0b941d28018803f2ba400880050b022b7c18d8979003e07e401484d5000612b45708a2d108205640f1822d044e082c30885ed002a2794294812080532b8c405831b0b0228e4008801f03f22ba40fb8841143200bc571801f12f23b1c5748adf01a2033c0648071005222d40158ae9116a160430d82791ada34b467881a515be0324636839300461a8406781a11d0e2b8c00881f905ca09ec1c88e491cbe0014181820b15122a14116803f05ce3b5c28a818f1c1a034c08d829700aa3174264841b041a164422883ed008500be01b8039005e25b4212801d04a20cf42d5813b005100be2c08ae91082286401b81a115c600440fc831b000a2b7c097838102aa0fdc02380590bb201d40a4822d006200bc17580e301ca048a00ecd6d1a5a33c40d2831b002207e4571858115d2210450c80370072012c636839300461a840d08e87101625e41728ec70722392472f8adf0bb23834069807500aa1b0420d83dd0206087c026809b028a082c03580d9081e104402083331bf22b8466f809705720a2400e82fd00f61644046404d843e13bc12680950c2a08fc1818192809716045748841143200dc0d08ae3101625e418d8adf084e0214092812f02aa011c2ec866b0cce01d412686c1124a248432383dc808f2ba442081f715c6202c56f858f04a20cf410f825902760e5c1e48ae1045a0c0c04b8360806f06845718adf00e2175c2138603006e178201ccae9116a21044bc8581005a0c0c11f8275012a0a34274810d12da0554170402d95d222d44bc802b89b6088c0c9402995d207dc008801f03f2160456f80250606082c11f822d0292096457082890355009650c8841004a01bc0a0402580ea036c1bf401f92f209ec574858115be016c0d4815703b22a3c0cd82c915c607dc4208a1908121a2c380863d05a6277c0e4819701920d1200ec3a70b02004407582c719e20c6c6b68adf09a2007404d8085070231b421083930dbe07bc202401d95d233c457180051ada0e0c0c782690c4a07c41c64019867e0902008c01115c6160456f8ae9074e00640fd848903fe07f45758ae700062b8417b81e301220304328401995ce38340088ae315d2000c57085810636007402d8ec7074e3a1c56f83911c92397c6b68065003237e40f9804702ea0d94350837d00aa106c6968d410956078c57280050bea0eac2648591003e2b7c02d800315c20a241d38e5f1d8e06d47248e87000a35b409e813f15d63b5c0af82e512f2114430581350196134401684f30606136c0c5401f845a007c09581eb0702059430f8651084a14d401582c1059a0b64177824a803f00445718ae900062b8426a8581036a0c6c00e84ad0962006402d8a1915be210414480d503c60e9c5728005001208b42468131009e07ac1c08165041601ac2f38807028e02243108651084a14d416d8307053e2bdc2f6802900a209bc00f401d80222b8c56f8ae900062b840f183a70b020c6c00c8ae5089a112c0b482fb00122bac246804f0702051c12482df00d6201c310896d05b6087200dc14b15c10066574801115c62b9c188858115be000c04f8ae102c612341d381e30471004e45782b080232b94575827d155201dc0a0400995be0bfc04240058b022b7c573831b0022026c1c4838715d2210400c80c9084e05540028925040613741798303012e006c0308ae315ce00440098e871cbe00742b7814f1c9238340048df91ada026c00282031a5a33c40d2838300461a842fa86db099216440698055069201fc2888ae119ba0e8c0f88405051613cc0c582ad1dae3b1c065401b86c20132002cadf0b022b9c18d800900220e241c3801900c22ba40648aeb0026179c092809b000a006c02584c709a6009201bc0af006d009609b8adf08221604213831b019205544208a190132061c0128ae5009a052405e803880970014030800900222ba400c858115ce109c18d8adf01920554575801b026e004c09284110bce026c031805900a608b40b48149143200942f284ad030e02f42588ae5023a00e6144813f04c6067c03680970d6d0096420816715c62b8405584f90b9e01a43fd87f307862034452817311520744491839680370184571897904e90066573831b00c22b8c002880b003225b403c80130b022b9c72f801d0ade053c0088e491c1a00246fc8d6d00c231b41c98cf10736019c69680230d4217d436d84c90036002c0f9828f00aa3a1c2c8834900322da44b6831b0a2201fc02e8c5d0096024c62e803915d2249402e807f18da0e4c724851119e207dc0508aa915c6202c57483870136009436283770ad605542f587ba814300742b7814f1ada31b41cd80230d4217d436d84c90b22350c0c784f303160ab405484f70cc2105410982a904823b1c19f409389e63b640c584511d8e032a03cc07900c22ba40388aea80f304dc57589790b1e028c1da4037814e00da038cae30bae202c51c81f706d616ac04e406780222ba40ec809b04060184571800515d60a0c0cd81f700ea17cc0b881368033004c56f8ae71cbe00742b780111c92006c6b680091bf201846788c6d0726002c0f9828f00aa2ba4420809b1c1a14445718e87000a019c1018a8f18ba10cc50c80711db23b1c076841b0d8e04dc228807919be006405684c909e616440c580ca80e3) (ReplayFast.packedGroup 5 0x82c36a4013901600a2006c0030bca2b8457480f5039d00262c08adf0006004457480f51082002424381c706061b52004c003002216045708177094e09b2003c003036a2ba2002c0830d560672001caeb003e112c226847b15d2001c00881f9000a2b7c02d8ae70006210457081e30512089c0988303010e022400a80fc800f2b8c00d801103f2007c172844d15be112c2468ae90722392472f85811ada33c40038ae119be0e9c0d180d505122b9c15d831b0012179c6fc838118da00844b6842507260e6c36f81ef0016072c0f986a106fa01540fb800d0c3e1b140e08e0d00ae15ac6968359071a0e142648491147203840f4805e801b2ba4724801f000e2b8400d8ae7089a00442c0844b15be0e9c15d8df900120c6c1c0896d18da0e4c66f8cf10dbe07e401080d5091a179c21281ef1ada002c0f9839b03961a840fb8ed705ca3b1c0d183911cbe0df402a841b08a2202c23d83df070a132413a80710b22087c065858d01e20b8c096804f07da188469681c100ad001e57481f715d2007c0d9844d003600442c0844b15be001c1d38ae700120c6c1c0896d08f60cac405822f043e16345158841022e04c402781c70c420c0c0e083a8800f2b9c6b6801f15d206cc6968cf1034a33742a3832700461a8419083a300360b9476b8ec70896113423d83911c92397c008858115be0c6c1298013003e11ec574858104a60c6c00d801103f2113456f844b091a001409d803105d6001c1818ae9108228ac03580410436009a003c011000a007c2268adf0896123418d803105d604ec23d8ae90b02094c6b681b31a5a33c40d28cdd0a8e0c9c01186a106420e8c00d81f905ca3b5c76383911c92397c12d816f012a001c006840f006a0c340a28343069605fc0fa40079bf22104515806b021a0df42d98335024e056c0ed8055151227740f8838d070a13241038451000e22bc45888b51d0e07842c88016800f2ba410f80b305e625b405d80b90702001c1224013828604c40278c6d028e18844058651045e041c36f81c1043e0c2c009824d00aa0c3c743820f1162132420d85911bf20d3c2288016804f0af407784dd00fa087a00bcd431c1a032c00b80f0803700440fc801f089a2b7c225848d15d205a427f802b0022001456f805b0092009c00d402b95c6007c0b48ae915be2b9c1de8011000a007c2268adf089612340b4838906462b9c01882eb15d2210427f8507013607e423d802b15ce2ba400f8841089a05a404d8adf0896123423d8581035208f454781c90a1a2b8414480c7006601c405f402b804e079c0b78ae1065628ac2d98195066a049c54483b313ba054409a804504ae)))) (q (q (ReplayFast.packedGroup 4 0x1a841048003101608bc18d8581070225b47438e5f00223b1c11e82e51a5a07e41c6830b1dae01542538a1b01fe25e4187841b0416063410f82610992114404a858d0c2a164406582c5038203c40f083b0801f2b841198473068d000600184a70b02000c18d83a7000e2b7c2f28085070225b45718a39002209b4181801300022ba4007880b084a005403983570036034400e401b95d2001c0128ae2802b160400183a7000e2b7c2f2808515c628e4008826d0606004c000880b0b560274016800715c6000c2f28581002600042d5801104da0c0c0128ae8801f2b8c40582830b56003c3be87950fd9004e2c0800303062b7c1d38ae9002217940038085030a08040f58487091a09b41818289009e02244bc8a19046e01c409181c908e9003e0078ae3050621040ec814d011e16cc2ec82bf01020edc443887d07cd002607a8ae900122a3c4208a190b6500264bc8008801b151c1498d6d03e20e32004c01b00120254001801103f2003400b40098012000c07a85e515c21fec574800700061794571809b1432071413a8841024e26b41d989dd0025002607a800908960e1c00a40098012001c00185e515c62b8404d8ae901ea043442081c314560cac05587350b66049c5448012803703d4004844b0029005e253823e802b160400881f915d2) (ReplayFast.packedGroup 3 0xa9c02a800300162ba4003800115c62b8404d880b002601fc040803d124a0c6c2c08adf06060e5c2d380d10049000e76b81f1071a0a5c2648591069211441d38e8715d20e4472f8d6d000233742a3800719e22b8c57083a305260dec69680230d4239241c68297099216440088ed703f200240018adf1d8e032c25380f1011608fa009c00115c2001c571880b045e2ba4002830303990016000800715c62b84005809b0006202c117800f002207e4574800915be079c002828d012a005a007cae903b2080c007400b95d20e4472483a7000e33c40008cdd0a8e2b8c57083a30526002c6b6837b15be021463686df0396)) (q (ReplayFast.packedGroup 2 0x186c00882c700123a1c56f81e7000a099403f808100ba2494303803d06e20f2c62e8d430cae07c47068c6d07da0a5c0c881010992105c20a8105042a084c1a48018800735b40008cdd0a8e0e9c0038cf115c62b841d1829306f6002c04d880b045e003c69680230d420c841728ae9072239247438e5f1c1a) (q (ReplayFast.packedGroup 1 0x8bc01640058016392457483911cbe35b40008cdd0a8e0e9c0038cf115c62b841d1829306f6026c405822f001e34b401186a10642000c006830b00aa) (ReplayFast.packedGroup 0 0xae915d6045401d8ae715d600040038ae1000600141818ae31016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000806000080004009000000000000050085000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000806000080004009000000000000050085000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000806000080004009000000000000050085000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 84, 86, 91, 100, 102, 156, 159, 170, 187, 205, 206, 215, 229, 235, 250] 0x400082000806000080004009000000000000050085000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)

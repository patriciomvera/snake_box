import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb956b236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a815) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1a432845) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10813f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e871) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x130830))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb355f2bc)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1d239c728e3)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3a472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109153) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107147) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a177) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc568ab)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x20220438861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758730c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10218428821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x16228448889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba56d236)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x10d1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d432835) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c668cb)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x15a29451825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10615f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2022043c871) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642a819) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e25449883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5602c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da334658c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc4d82302)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x109159) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa25449815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c147) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8569236)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec578ab)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc8589310)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434851) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb1d5c2b6)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1dd)) (.fork (leaf 0xf21d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c668cb)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10a13d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc658523e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd219c32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x123816))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6584b)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4581300)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b897)) (.fork (leaf 0x108a0f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc7d8830e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5589b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbbd702de)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x115195) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21e42c855) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x105153) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 2 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104147) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc758723e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21842c855) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c4f89b)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f42e83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021c437851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8d6a236)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177e3ae8b750ead17763318ac901c2171e084810b068d17165458a7d0af1170e567826d163a09a22e0c09d159d16fe0af809d0b66098a2decad1125e0c1449945bb959216e4211834306260dfa2dccac90846021c06c45b58de22b3c2d68ad28b470f4c1e883428b370eb41d983468b2b3d747b643d987b236ea2b6c3d91b7115861ec8db68abf0f646da454f87b236ca07bc0f719a5152e07b8cd08a8f03dc667454381ee33322a0c0f719950e4e1c98cc48a7f0e4c661453d87263302293c393197d14161c98cbc872f0e5c65344d5872e329225ec397194512be1cb8ca0895b0e5c64f44a58852311224ec429188512062148c4088fb10a461f4479854a308a1f7c3ef182511c61f78c108837106c602443b8836300a1d2cbf508760e945f3444788762f8a222cac30dbd110e5618664866b2b1419a4057958a015a220cad31532220c4fe443f86aa13f221ec75d16ca1d6a218c6eb0eb510763b086d90e550fb60808aca87b336bc0008db08757021c03f43a1959a1cb439588c506fa011456441b7836e1cb21cdc37f00be0e1a1cbcc9b069e32721c9ccb91976057e37c8acf02be2b4a153cca9162a32aa07bccc706ba3322073cc6f01ce31c2005c00b190231bc63882a700160edc2148c8101ee30d46228c570016320c62f8c68854f312458640f798e231bc6158b071859002e21e80f70852311c1db8c39083a30a41f78c19054e0e5c1cd83a107560e4c0058f6b1ed22ea2005c00b176d0e4e1c98bc487570f645e743a187562f721cdc3a117d90e5e1cb8bfc854f0fb460540f788520edc15283ef0836316c62e8c49188a30d461b8c2b185a30946098c0501ee0e941cd8be517ce2f845ea82a717a503de5fa8bef17e203dc218443d98be31b221dc43b17a20d2c5e9443b87362f52218c6a5159510a661d835118790ede152841d184d0a962148431076e0e941cd8bf717f22fc45f28be717c22f541528bd28863106c603442987de305220ec41d08360fb4604441d87de305a20dcbff000630021f7cc0d069a303a1f6c397076e2fea1cbc3a1072e2faa1d0c3ab07422f6a1d5c3d907562f321ecc3d907da3da47b38ba687db002c5da43d987262f0a1dbc397074a2fa21cbc3a1072e2f621d0c3ab07422f2a1d5c3ab076e3d9c7b28ba4876f002c5d943ab87262f021d2c39707362f5a1cbc3a1072e2f221d0c3a1074a3d947b18ba2874b002c5d843a187262efa1cdc397178e0e6c1d08f611ebe2e7a1d0c00b17590e6e1c98bba872f0e5c1cd8f631ec22e821cdc00b175d0e5e5de8393958a2ee2005cac1175500260048b5d00150e3e0048b5b00150e360048b5900150dee0048b5700150dde0048b490015001e0048b35001500160028af3000d0d760028af1000d0d460028aef000d000e0028aed000d00060008aeb00050d3e0008ae900050d360008ae700050d2e0008ae500050d265638ac315bd0d1e5628ac115b90d165618ac715b50d0e5608ac515b10d0655e800a867f2ad4005433d955e002a19dcaad00150cce525800a866326d4005432f9366002a196c899000d0c2e44b80068613225400343079126001a182c891000d0c0e44680068603222c00342ff9112001a17dc85700050be642a800285ef214c00142f590a2000a179c84f00050bc6426800285df1c0c00342eb8e02001a173c6fb000d0b8e363800285af1a3400342d58d12001a169c687000d0b463408006859f193c00142c78c9a000a159c649000d0abe3218006855b190400342ab8c7e001a153c61500050a9630980028537001c308800484c3001c307800484bf001c306800484bb001c304800484b7001c303800484b3000c302800084af000c30180008487000c30080008483000c2ff80008447000c2fe80008443000c2fd8000843f00242fc800a841b00242fb800a841700242fa800a83ff00242f9800a83fb00242f8800a83e700242f7800a83b317ac00441d78bce00220eac5e5001107362ef80088393171c00441c78b8a00220e1c5c3001106862df8008833f16f400441918a8600220c6c53f0011061629e8008830311140044177888600220bac441001105ce21e800882e310ec004416f86a200120b6c34f000905ae1a6800482d30d2c0024167869200120b2c3470009058e1a2800482c30d0c002413186820012097c33f000904b6185800082570c240004129860e0002093c3050001048e181800081f70bfc00040f985f6002207ac2f9001103c617b800881d705dc00240cb82ea001205bc173000902d60b88004816705bc00240b182da0012057c16b000902b60b480048157059400240a9825a0002053c129000102960938000814702dc00240a1816a001204ac0b3000901f6058800480f702bc0024079815a001203bc0ab000901d6054800480e70294002407180fa0002037c07b000101ae03b800080d301c4000406780de0002032c06b0009018e034800480c3019c002405f80ca001202ec0630009016e02f800480630174002402f80b60012016c031000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x19402d861a8207040c56544318ec210c2173c5df05ce1d941a447c980c60d1a3d1c7a317e512062408c788b1f163c79847c78b1e3cba3e2c48118f51e4e3c98c1e8f071e0c61747c3808201941c046f984ea09cc1a3831b0df20e1a3e0c24f162e094a1dace21076a388a3dfce6f12ae39c23dec37f02ca0e023dbc005068d1ece6ca883f1b251ec66b48d4d1a891ebe71088f71c451eb656480d91612035a298ca450a622b4a3d5c15d09711ea61c38af707051e9e18f8ad08f4b2b3c1358263097201d406246a38a5e13ca331c15b159d17c653b8a7115c513ce27d8b4109e512d618f859d090d12764a9894f15c511e62f88ad688530c6c261848a8777198c1dbcac901c22bdc06e4397863e162c2434393959e09c413542a782921aea152c41312ae2b4207bc4510a12121a073c4b515a5039656984b90962058c4428334819338841dd8e2280170a9c3d280f707260fbc65b8397093a11e400582a5076e10a464b8c851932312462f80e51892321460d80c9159103966118c3701ce31246438c85185630b407286a31595039e6228c331886316463480e718f911e623c8c5318be319a24ecc5f093a31a463f800b19311e960c58ce0854f33d467987a519c60a9c67247a587de32cc29f854b09ab062c66f43ef89aa1e942408c7f07de127463547a5992a120463c8c6f18e2324c6438b0f190912061f78c5f18cd106e1d28c4e87df0e9423c8c54874b12043d287a707de106c3d183a48f4f1e4c61047a58f0630c23d1cbef0c6e2fc23cecda1000e368a3cdcddd000a377a3cccdeb115637b23cbcea1133e3a7a322cf010a1a3c0a2c7c6451e5a163c79546458c8a2b5a3cacf4d071e3d3a252cf5500123d5a24ec47918b212943c183b7186911e624e87950f2611e23cac78318651e4e60d8ac9012630720c5ccd50316335438b8cd683172b3466b818b15a91e1e6e788851ba1098e1318ace8f0b112430842999ab20a646ad47839856027c61647819c3638bc7188e211c4638545a28e0c8efb0d243bcc351068d1dde37587588ee323e43b844d79dca135c773477191fe0d223b6c15f013e098a3b5cad30896131c25a42b38eae0b9c15983488ebf24d456842e78ea60b9c3ab475d87960f041a3451f8a3e0e6a3aacacf02aa1b223a4ca5f15ad09b61368ace887f2b54296843e8aef15dc56b47278e4e2b3237cc27104e609dc1a383bd0df22b823a2c203040a0d0a3a0c3870736123c243816d0e811d0e53c89bb14d11d0605a83468e7704c41a347358a06143c5704721904220945648acd0e3f010c06d471195c20b6c13882688e13220c4a5470795aa144c0c184f48e0b2c0c128470384e60504129470180862b3237fc5c7068e00fc07145978b2e09dc12746fd82b6098a37dc2cb01b91be628183bf070d1bde102807e8deb142c2298486818b130c26283468187030c06283428de711a423383428ddf243448983488ddb2b44436898714f21b7a374cad112662e2c49a46e58b360e0236fc92f15a118764a5861d12851b26139826a8d8f098c13480ad0d8b09d41a346c390522b2421186c18122036235fcee514263b9a35ec96912da0d2235dc24d15fe0942286c50d15a91ae60a1861e8d6f13140a1848a8d6b2b5427d8b4309e91ace262814309190a266ac82891ab51ac6722891b1c8d1abe31e83450e26205a355c8a3068919167958f2d0c8a29fc56846a992ca257c1a446a79a1e3492352cd5904f2356a34ac70d0c0d1a3e42f8934820b0414565468d95aa117429686788d1724dc568468988a2185a30cc88314861862343cad508ba14bc33c468590f62522341c4dd15c11a065008b8f140919fe389867d8da61b2a33dc6f113f919e62798ad48cef2b4c54c85f9140119d678a837b1e2d19ce56582e1020d1876169861c8cdf3b947738a1914360d22336cacb0cd70ba40834669820e2b2a332c99d0c0504065658b050201027e04f867d159519867218e568cbb3aac1bb8eac8caf3cdc32b465b95960b940804659968e15e229dc4510ae50ce629d83388c7f18fc7a046578c7e3cfa202c40515a11956225864c8ca7280c56942eb959a1c9c17587248c832a6432046518b22081c2bb464f8f121b2a326cad70b5a185a202c40316761012325c7630ece2b8a323c37b0c8d192677284c71dcd191e28084bf0a421512322cf2b0b3e3cb2321c8eb16ca23a2320c883128518fe79d838d1e7918f63d0879f068918ee44f86128c7326644a446318ea62de43aa462f91e223cc571462b959a1c945bc87228c4f2a3c54b8ae28c4b21ec470461f89162cec246461795ae081c30b461d865a0d2213fcd5904fe356a30dc15d0a5e076a30cc8e3172623822dec5bd15a1185e2c685788c2b2b4c2fc84408c2726644bf45c9871a172204fc09f159d15d62ba8ad686af0d5c1a983428c23121c24780b509860d1a2f4c35b0bd1183e0ae84b08c1b2b5c3c7860b94fa2982304cacf02a209b2303c6f10ea5181643f89428c0725245c889468c032a644a145ff94ee28dc55d45fd801228fc54a8abe8bf72b2404882b901b917e64e289c7068917de47a88ef069117d654c8ad68be711742f8c5ad0ae117be2d78ace8b7725442dd45eb9312260c57145bd8b7a24cc2ddc955069116e62dc85bb0bd30d641a145e7959e16b42f2c09d04c5178e37889c70d95) (ReplayFast.packedGroup 6 0x206e6fe8e108f3b37f470b47998f3a1e6240ccd5f1ae520566af8d78902719146a447b39a6635223cdcd331a9d14162828d248317062c680479599d234023c3c18b19f51df66748cfa8e231c4441b8e748e2319fc41a8e608cff19fc4198e4c8cff153c4178e3c8a9f14f43d98e288a7b11f43cd8e1288fb19fc23e853d0a9e371233fc7871bfd11f633a847d1052362a33ac667104a35d2333c64f10363582327c6451032352a322c645102a34d2322c5051026349a2a0cb2d0b122b3c2c187108a0b0eac2a08d1080db006c00e80031596171c0258105071601b21d5c18b0a0a33f21abc34d0026168c1d5418b895a062c6754033801e00341a5805106ae00ca219c9a908650f061e588fd120e0f043be45db8e3226fc1a786f10dae193a223c34f13861e7c33f4439935a199a1e7c439079d016621c8058866f176c19b43a5874a31d42238795191912b61d284ad0cea31da2c7c6450b1d20e641c858e9087191442148919072210a447cee31de522367708ef291173b8c77848899dc23bc2443cec11da121de7608ece90e73a3c3c1486f9cda3a02434ce6b1d01219e7368e7e90b739ac73f48599c86396242bce1d1c65215670f8e3290a7387c71a48518abe38221eccd7f07b1213e6c083d8909b35546b5484b9aae35b2424cd2d1a7d002e0058d1c908f002c68d43a5908e0e946284847989a3192252cf450949152e7a184a48a7f3d147a444d59e863d221f7c3ef1a0911c61f78d0280170fbc0058d06883711c467643ef908e13542a5853f08360fbc65a484788e233c2422c47119dd12967a384a48c7f3ce431f458f9e52163a421cf270b1d1f1e79287c690833c8c3e346459dfe191241ccefd0c891e8e77d87a28f2f3be43d147939dee1e4a3c1ce9d0f0515b674d856c8cbb3a6432e87971d49197632e8eb0906f397441ace49106738e4417ce250f67383c3cdc7871bf5157e6e5855e8a8f37242a345439b8e150a3cccdc30a791e1e2a787990f3637043c38dd28f371e6c6f047998f3237ba1eccd9107b1149e6c78526895f3634257479d9b1211f22a7c8290a9e1e746c387b31b2d1e763ce8da4905335c4412cd5d1037351c40ccd31102b348c409cd0d0a8333e4282c18b19cd12b6645844683171e540c585410a0a32b464484ac8317062c66c479598e619d66268c6088772f8421d459597be10ea252c595094a1e547a944a5894a3d6a2cac5950cea1e547a84675894a3d62322c6751e26191478446758cea3c723d1c7a31e22191478347a38cea3c6a3c9c7931e1e191478247938cea3c623c1c7830f2e3aa23c1c65d1d6915b62b687971d4d15b632e8eb28ac315843cb8ea28ac31974757455f8abe15843c38dda8ac31e6c6f4455f8f3237da2a3c5470abe1e1c6ec455f8f36379a2a3c7991be9150e2a185470f0e375a2a3c79b1bc9150e3cc8df28a7b14f42a187871ba9150e3cd8de28a7b1e646f843d987b214f43d98d9e8a7b1e746d645278ada149c3d98d9c8a4f1e746d544af8ac212bc3d98d9a895f1e746d4447d8abe11f43d98d9888fb1e746d3447188e2151c20d8cb10a7911c60c58cdc888f111c2a18527095e32ba223c18b19b510ee23e87830f2611c421d84470f4520460228ac8901f3c2c2988f0c9013270c36b878f05f91cee74a8e930e763a4c2128e948e77262c568430d80020e1c1cd873b061916be2d685af0e122b4a363c6c7159d1bde1a6809d0ded04ce1a7818f02ae04ca403c001114e21f442c47778ec21dda03fc34d010a01fa3d3ca7b150229f43d3848e90070d3405d809d00fd1c1613981410e0a1c0a33ec34f0cf91ae626286b88e871d0c56b46c9959e054436447fd80020c54226830c8be72a645698a9f0c1e2b3a20ec41d1599178e56b8a7b13822982279c34f0bc506fe2f98ad6820f13cc56a4061959601840188106837b2b340de8b11037d0406080810481730d4405c45798af22b5a2b8c57115ad15ee2bd8ad6896312c4569472d8e5a2b321ffc3ff15a11fc6000885886f70dec52647ef93fe2b4a3f6ca0715a51fae5008ad28fd30e3455847e7800a226a3f2c9fd15a51f8e5028ad28bc30e3c2f040dd81ba2b223f0c93515a11f7e4988ad08bfb26842fe47dd80020c323edc93315a10dde1bb89b88fb30d3c09943fd87fa2b42200c40115a1100e2018ad0880f101c568470b86ba1c2a3ebc34d00fd035e06b8ac881c3038456440d981b22b2206dc0db1591037e06f8ac88fab0d2c01944b389662b4a25dc4bb15a512e625c8ad2896f12dc569417986ba05e22a2c37b0a891f4e0de8acc8d97000c03641b983722b320e0c1c1159913ee27d8ad489eb13d456a44f989f22b5227bc4f715a90bf61a786ca84cf099c567426984d22b3a132c265159d001e00382fc84d709ac56744fd89fa2b52394c72915991c8e3918acc8e571cac56647258e4a2b323e8c38f157500260048abe8f8b297c56b45ed94d22b5a2b9ca6515ad13365308ad681ff03fc56540fd81fa2b2a264c57315ad12f600485ec890313242668ae0883712f42408c8f1922321c6428c5f159204445658c6f18ea318c20d8c490d3512062408c6f0f8a2b2462f8c630836312406047cf84020b8415846a99cde1aa473841bb83762b321afc35f06c20d0a300c8830c011f3668487691a151f2e22a83428c3700242e985ec8bbf))) (q (q (ReplayFast.packedGroup 6 0x7ee06c807901b507d66848d0b03ea07ec1a34ac5863e14241bf40b1837602c43e94ac3849602cc1274ac1821a043c5704abf82de0d1a29dcad70b1614ea55ec5d509992aee28484b4890b130c18d84848dab1b4c36a8ab98b1a03da119c2370466121a256c3a5095a1a5c6374ab78b1a27e255ac83f04d528961be8b41070927c60808a4513ab10944d4897e933f0d741a44979919a24923c3ca3d11e6267a2cac59513e114164078cf71592275462f87870d4e287c28248738b2a25e241cc59510711cee39d88728ac3289439d85608f2716543c9465d8e761972422c80f10891e664be879888fb203c4be843b08fa385a2a1c97d0a85199e407843b0cce35e22a3c97d0a8d21464be885088e3203c238441b901e106a0c5c43b101e062a1f7c80f07dd19fe21d897d101e19fc72f453d901e25f421d853c904b10ec407897d1049204e407843b1025193e407843b0c9d153e21d880f12fa153c71d4ab38876203c3c34675901e10ec33a4ab18876203c3338d72955f203c21d85048757203c21d83aa895b203c21d84ac874b203c21d83a48c8b203c21d86451a9d21260058848906b203c4be843b106922462ca88908b1f16542c748438b2a210a3d1c5950f451e5e2ca8796910f28944434877944a21da2b6c73b0ad91e0e39d8e910f052ab65128ebc9557289475f4aa995c225dc280848c954b2b24085803d01c12a8e0ad87d8953f06ec02e81c0953b0d1c062831b09112a6e5698a9582ba09aa549c44915a52a2e0cc819b06852a1e27c8b2509f91fde3528d668fe71fdc3f98348950b2b3415d818703752a0606f8af501b926ae43e89aa94ff2b343968b710e4d06e65668043058606e253bce210782388a533cad50a6e065433c4a65907e2b3c10385c294c72b44048859d07f9298621d880f07561f343534a578a26061c527c4f516a213da526c2c301b1292e1d783b115c1291e04880930dbd291656480db15fe037a51fcad50a2605fc27c4a35811609d41294a29828e28a2517cac90086108c36049ed8b3a27b2514c0430a360712511c5951dbe27bc44788430f2e288631f88410cae288a269ca1309a62b4a423c0911591002e4078847145233dc5138a21001528a6238800a944f07946714a2595aa3adc22b8eb8901f32a40a48caa8b2b203c56a443b887620442ca4a239e961292510c41b07dd287e3e68ce4943b14b42584a17959a00dc2858a15828e06ea507ca29144e0d2234bcc8702223212349c6930d2e0d12506c05114150c1618282ff1295282e01b87d4941314bc27f4a0791062822502cacd14661b743154a03862e280619587dc93ff00ec3ea40cb81960d1a4fec53111c90ee61dc834693f316b42be49f7959a1d8436c841d16be1cb24fac50115c127ce3b083488613250c184894b05a60d224f8cedf111e25e44f7ceed1dde19247698ed893db02444d949e19db23ba24eec5930b910e9662f83a493ab1654022843a9397380470a477b9a121dec68549c99dca28a477341e59a12079468549b995a6039c59e84b8936f3b1c76c49b5811603124d9c147049526c62c6857c935f042c56546bd9cde1af473842d785a60b443ed42d585ae0b543ed49ad828e12324d5c85f0fe1085610a82170685268604d80b8933f23945c688e6933b2a642d98ad2932b00041a14977898225da366c94b05a6250a090c6cd05f9046e6438c85023604841a3454585fa0d120f6c1ed0a8925ae4b58ae093271c5c56649919cce39ea040c0810fad260673d8e8a92fb36f41908dbe90eb14b427e430990ea252c18488ea830b061457042af8e4a0abc395497b854a0d1a4bcc8910f2e18fc42084d50cae152a4bbc4bf15c125ae4b58ad292eb34dc6a647cb8f962b5245bc8b70c8525b631a86189273197c49c496b897e14a425c49698b760d2443a894a92cf2b5428586b492b32b5c107894d8b221322482c5230a0213f2480c90512022b8a4a3c09500f6037a432c865100d2516289804306fd25061338b1904d1244e2c58912927b2b342898147127a06240dd493d959a144c0a38315126a06ea38dc71b0e320d1249bc71d09e924d60c183428d031a04569493385be0ac238ac7150e260d12498c44f089a0d0a497c13b02b21f62496c38116720e1228fc39b0a3e28d456649298e2619f2436cad110da22ba493c9bd137e0d12492c8610fe1247e42f8806921f26f4487459f8b3e162c2b9491b86861d140994919941e28441a449138b3e1332487c863100d1f2e27a8b2309f9114e22987ca8d832b2416186c0921b2b442c8808907fd19463288ad69217087410d834292132b24161808501b123fe18a8343027a116c10d88fb82ae1f6247cc46508c60d0a0dccacd0a36051c0dc8b1f037507760ee81e1068d23be04883fe91bb0c7c28d837e82fb0b7c15d817d0561236e56682c3027606ea46cc039032a1f5246bcac9008a10944c380d9119f024456848cd9382270c1a248cb9382231643d87f0884b262c2128ad09167262c4c38ac90a26010c1c048af95a2261c36f482d8e1e208440b443f8a122b54224843e8bff26341c7882d0bfd22b656480e11602036a450c50911370d5427c489982b612c244bc08d01b922567628eda91273b1476b45619d763a5c2b048379ce63a1241ac67f1cc920ce7258e64905f392c72f48299c4e38ea412c47d1c21) (ReplayFast.packedGroup 6 0x26862e389a08d8b09cc3624b2d959202fc2fd4b238962058c25c4a0187a20c4c1a98a008187066c006835b0072030a58fc50906360d6c58cc03906fd2c3e1a2869c961b167418e87848903043408784810b8d27d628389f48e872a643a140c38686030c3ea4b0982760712341cee51dce135c34147f39ab21fcc6ad4b0387062cdc1c04ae58bf22b92467cac9130e233a37cc50902e907e628486f880bf017c03180d683ef07dc0fc8ae0960302ec05e834285e7131c26f8ad3068e28641794adf88422b823e1c7bd0f860d1a56ecaab1d952aa62128174953b2b340c1818493b70244376496f966e100a440c53711411a86569852f0961158e569852f097113462688a1315a501b60368ac8890b142c56643cb8d3e1a741a242fb95a20c743f540ff812622ba07ac0fd161203fa078c09f128502a62128987080501b609f869f01e20d3c2e585d10a9a158c2ab8881015213a427884ed0d3a1a645658a59068a17e446682f905f62b4c25c84b1072e121426285c715a20314260869900da027c3f6406d8d4200fc1e58acb009601b4082866901ea10b455443cb8c26266421289870c860f2c496488181e215342b185690fb21a742fc88cd15a603dc0a78509153a1a844d7888109da2b72440c03f09f20d9452247ed9332250a078c56701e20d3c34f869d068a15343f688a710f61fc23f6c69f069e1a741a28ac906421fac431813f0cc51fae5688407160210023f0cad30fda2dd43f547df80960402049c09315910616566851303091d7e5078003068d1be6496803f0df11b963c68a7d14d5061602181ba82eb0d5437240f181e22b441a7854d0d3e1a741a281750bf20612331c32101ed072609b82730d7506164878807064204fc07b4175830a175407885cb0ba215342b185570ad21424569869f069e1a741a28175119a07240ad8ace82eb2b4c34c8ac90d422b443af809302ea1e3453e86630d421a640ba813f0d3e0d3c34e834515a2121c3ec832103062b34416883f159e255c13188810fc11d7e569869915962b243508ad1027e1234243816f018a0c8426285c712ae1f7c3af41c995a2218c4ab89db039225c43f847e18d16027c4b7894882eb2b4c5658ac9027e1234125816f0386031426284bf057e171c5708175007e29123efc4250d1f00fc5224185959203c42e585d10a9a158c2b484ed09d6138c0c280930d1e1a7c1a7869d068a2b444318a7912ae1f7a347cadf1592024c34f834f0d3a0d142fc868f12ae2b42347c68f0fc210944b88741064221fc3f84adf95a604fc56e41858d3e0d3c34e834515a22b7c4c38957030a07245874adf959222640c247e18fc20c8409f84868d1f2b444c3868e95bb1f6424a848c85e7000c1a441c995a2218c53c868a830b1a7c1a7869d068a1a645658ac90d422b444ab8185069e0d145688b0314fa2b7409c8adf0fb106161a385c7007e0edc06f8175030a109434f869d068a2b4453e868b05e6184a0c2c2bf030a29e456e4185827e093424681c903092b7656888630d1625c4465489982ce05ac3d440f1869e17542a685630aae15a42b38add0a1203c427684eb0d3e1a74564834511321a7c1a7869d068a2c3405288a31632228c43088ca9633121c2468321092a2b4c2fc8b04961b1a7c1a7869d068a228c3ec8adb02762b3458c8b0301661e345864b19868e059c0b0816f01ce123c43f89789133108c44c8b15114e232a58ac31f0e812c1643f87f095bf02bc246432394f629aa078c50915ba17542e585d10a9a158c2ab85690ace03c427883228c33266430c4adb8d4226bc58d432381e204fc3ec8adf02be0c8c52e8acf15462b4c34f863d10fe290c3f2432391561a7c34e8322924b270449249db90fe2c6233bcacf04d62c141334323869e0d140af8663163e2b4c33b85f915b61fc44ed8323090d2c3655a882c960704dc3ec80ad049925ce35089af1501181609d83eb8586092a078c0f1159a060c27c439388462512078cac901e20e4c4108af5014e13e21c9c69f069e1a741a28ac90d321a845818817107e0e4c58188170d3e0d3c34e8ac909f202a40538ab5072e0d1453d88cd15b612c425c888502c203ac1a383eb11462c321f5c8cd12f21fc4190803f16290e4e1c988cd163e108c59188a70fe10e4e5658ac9027e09341258487091a03e41f5816701d60d1c2e3899901be00bc1f6866902e6027c4bb8ad315321812078c69f069e1a741a28a5d14b62b3c44080f1114624943f88321164903c634f834f0d3a0d1456788811592108c44c8acf0d3e0d3c34e834515921fc44b9894b128613e420b840f054a027c054826701e209cc1c98ae0964b04fc243489986422c8c3a0488190fe220444c8ad287270e4c1a34b238642218c1ff49259146249258fc87f11022b4c33184b096372b2401f842301bd2c6644084b0962b108c1bf4b0f82ce05bc2474b0d807e2c1e2118ac496071c5c27c4af58596092a1c9c3c7084600fc1c040f18f1a2b3c1c9827101e2093a579ca4308812bc64cc870895df00fc1a34aed868a17e443f88a30fe12bae35089af01c12ba634c8aca95bf2a6456f4ae793762b9654c8a6a935f1a644d78ac895bf2b4c5518ace95bb0244564414b826e052c3ec469b829e060c3ec40c181821a6c5654adb953229aa56cce0d1c5638b43d78df910352b1e56b899d0ae5)) (q (ReplayFast.packedGroup 6 0x3e656a887516421a3202cc72d16be1caa02bcac915aa14244cc8ad50ace0f44091812b025a000427e8531059e00040e6812b15aa159c43a8bdb025a13d449b801700220304000812307a22ae42a880f908421a7c1e5869d0d322b2c08781c705960a7c0d7819d0d5e068c41f8acf00b2291436a803f008a1cb43988737088e015c5ab8610838f043c34f83d115a210842b3812d025624dc000812702462ae42ae856f076e036c049803f079a29e43698ae717921bb40af87a901ce19dc1de80eb038d0f3609681230aa221dc24742cf95a6180416783cd110614c44cc8633115222941ca88e0879b08cc1a2438f903e209c57142338de218520e6c69f0c79071e03d834681f30f44568823314f2159c096812b09fa2b54290852b10ea2f6c27a89370002049c0918ab90aba15442b7869f07961a7434c8bed138619f43698acb14d6057c5678677151e2a5c0738af7038e048c095801700220004165829f035e03e40ce86af15c2068c4188731071e07341e7872d0e560e844808b5f0a3e0f3257bcaf708562f5a57bc5e117ad125631687650ead0f360b683cc8467159c096812b09fa2b5406081230aba15442b780f717ca123c261849517e21544091812d091e159c09584fd15aa14ac2158af712ee159c096812b09fa1544091848f092a2b545f2852b018215742b786991596120415f80e1046619da5f8c6991596171c5f8822f0ced2fc624780db007e21da55ccad50ade15742a8856715a22b3428984fd126e2b24021869915960f2c34e8bef0c760dfc215842115721a7c31e8ac914f22fb4569852b0a422b3c5f8815f17ae19da5f8c80917e22f22159c8c905652fc65eb82a697df10944c3894497db1a7c5f04beb800a0d223afc4d10ebd01e603c8b68815b2b3c1708269015a098a5f4cad3143a14b405784ba97cf034c06a837e97cb03dc2848be3816a123a5f0c63d15cd229656887a9130e22944bf4b5381162d4a50eca1d15a52f7e2898acc8cfb270c33e4bdd82be111a5acc09b16b12f6e095812d0ace2b5428487ca97b32b4c0ae86a097af09dc1388ae0905705244158763036d2f5604d8afc97a7057c5e44bd194ca0b2c40b4bcf959e09cc0aa86768f23207441888168f1f1e3c3c883448ddf38843778e22979b2b2415c8bcb959204245b44adf88562b7a555cd850596360a1f7caab07de2ca467f43ef87de345a594cd091a162ca467b42f39dca0bcc7734bc9919a151255cc14715712f1e12580f904992f16101846115452f0e04882c304962f065958248977f261c21280a902ce0ffa5dec3270fb928f6284831506fd183e56985ad0c1d240e51e890311c5253656b85a3129921d622e8874941b062450646899592108c02187ac86af2c041ab41e38d122b5a0efc1e303be2b825b5c3470d8a023c04ac079012a2dac05c4bbb99ca1e545668d131a2a079467b877c93f73b4c4fd8ed49773217c3f84933840224ca5dbc7bf1ced2ed656687610db61caa5d9c09104952ec62dd834910f2252a5d7cd590526356a425c84b1aa23512563c2b9110f083c158469594861a5243bc4c3098a03142e38b688f4b1e94569473b8e76221a3c1c783110d150e3c18876895f12bc2a1447188e2345a555c3ef1a31221e55588868cbb2aac766455f8cba39cc74445478a8e25f42af8e0a955b151c7034a9b8a8e381232ec65d155915b6746856c836f20440db45b38b662b3a165c2cb15910bc617888ca934300844d040df9592042c58080de92f3095c4bc488191022b52477cad10b3a23ba331c8630cc52a4e2d68ac68d3704d434d4a57959e2a644ce8a9a94530b0c5144a0d817a2832524cad51492290c54984fc935722744d54a0394ae2b52226c44d140521964de88649403142456a492f82f624ba450c8a115a923661ad88d88f572b4c2d687aa86af00341ab446388c628024cfc8fd0eba241c4cf42f389c20bca543ca8715a92eb63c486d10e260bf221fc43f15a9110e04984428f2b21143ca4897912e2b225d5cacb0136040a5d4ca990bd92e9e53e8572974b117c230834297471e342664ba193e629fa5cfc7dd06851c2613485c315a62a9c3844b9595ae1bcc2644b938de61f725c7ca7915ad2e360a38acc9717142427a4b899d1615b25c3c6350ea5147628e85e0970b2b2401c80de97031b5c17e4b7f8eca1d625bcc6e302412dde244848f029214343924b0b843227e257dc0df1616035a22cc45908b60d0a060c0c115910416565810315f604125bac73b10ed2dce35f8ad296e30f141e48ae096df0eac55786a703ca33da5a7cb4f0f7e2b4257ecacb02062bf43344b6b80e601d41274b699592022c1db4b67814e0d0a5b2ce7716c72ab4743865c96bb026c56749418042006456786c50136250232dcacb00aa196a5adc941159d025603e80a3049d01e603c8095049d2d660108019159e0b8436349f38eca27ca5abc09b0cd12d4e010801f00321b144d04b4f9cde10647384b4b8042007c08d8ac8930326042b643c99c420f2471141d783ae075408143c59c460f147104b459c422d147114837906e15825a4c77b14ed1aae45286aa96873b0c763411182222b2259ecad3098a05544dc4a8195022b2259dc9770232047c0624b3582d60d1a599cd4d1ac52cc62ce809104a912b65648c5f09590a2601e81e1038909fe144827f15c1) (ReplayFast.packedGroup 6 0x123a64dcb8915ba288a64cc65d1db923f663e88188dab388471186d511f92b666228b4515b1049664381251909325e56786a51ac506ee56680430375047608e8b3a936b2b242628481136932566bd852689a33b942688ee69813051c60444a39a263102249c4a30926122a649ce2b18893246045859a873f0e541cf87a880bf017c1a34c8f877a2f5a646c77d0d4d322e108821306850b6616c8006870b10841c24c8996560992641cc5d1dcd2c461268b11049d32063538d3898ff20ec5c34c7d8d4e1eca63dc7c70cad31e640d8bdb105131de7018e148ea71d4c1334c759cc631ce7158c451c9d31be6848d0b03ea0d443b74af995ba3c8457c4c6d9cc62d92635cd77095d31a63538d391a99020e04187d698cf1b1412a4c6580820ecc1c14af99dba3bb41e6c79714410b1616283cc870b0e1c57c838498c716340a3851b08b2121a33ac6750f31318628d8c3698bb137c2708346936b2914564803d136a2a02507cee5141e3b9a62dc7610db61ca2116c8371d9108a6114822d090d013e02780bd11b123ee10d88fa98b300041e54033807200ca62bc2c908560f3262acac30dfd1f3e05f82b90f9d2c962c68b2498a70b6c15f80068d230d143484c518b4a160c2bc4c4f903620a2338c85f1609199612d85bb0ce2199207ac0f515952e8e56b8a7d17450a1e6ac82871ab5313641e80089897026c1a34a8d951a17b23ecc13f0fb1240632587588c5338844808e2285cf10c41a4862905cd1b6656687610db21cb2624ca9115c5194e56986eb1436194a50cca190fcd1dd667b8ab30ee9231643188c48eeb1a9c50f8560826b053409a476f8ede1dd41a44c4782762f12611c863119530864ce85ad0bd90a4e6ac82931ab530061a8834882f305540bc4b6f828e1c42597c035165d2aae412882891fb23f41a441a395a63b4c76c81a29083210432b497d8a66292a2bfcad70afe16942bc480f8afe161457047118b4229e42434595984616522b0cc2118022dba21dce3718023084555856112fa10ec40787111d09288e6118a228a0b3004610850494c330846008a60905338dc414447d98423004555847c8ccf3004610866690b338dc42c46619c6e19820c5cc01031519fe71b8c0118422aac33f453d9802308429e482598023084412481398023084409464f980230843274ab398022aca33acc01184219d2558cc0118422ac2557cc0118422aba1d2cc0107491a9e61086a68c8b3084600864490933084424400b9842002c6968d40906b38dc6108c01155620d231fcc230c7d195e6118656988b38dc71f4c43984234aa620cc211a5130fe71b8e40987b051c2c68490965f011c3ea457b95ae15ec59784c898772b4c3758a110ca530e609e87d8986f051c2c68486986b05343ec454f984238dc600853d105230942a74a219846210c5104c338d4a350a05bc0b704a1283e2688351141d30c619087a8985f29e40488ad0851f0a3c5704815902a12ba3a9c15f0ea530b656b8a7b174506ee28d81ba985704fc43b4b3582de03ac1a340638142018c59a414f829e04d609a87d89853146c1be4c27974e2b5a612cb451c19308e6118ad31e662a9c79a4c239e6616cc79a49139aa61ec214bc58b15ae16844898b9d0ae50a1e1438ace85270a5c149834691f704f447d4c219a3e08246904b1795aa144c3e547f7959e35146a887f684130824567448b891e2c5c2454b999cee2e6260fc04102e9307656e8edc9837229c4548344902320441bf4c198bd61a2a58cc4231631303e2118c0e982f0c7c07b4935831224d260ac8190f311be61a3803f0df1304e18f858b091d304618f8386981f00fc1c44c0d88a62a2c27a430b905e20da180c30106161f82141cd590506356a605cd2f0d4a34dc5994c098b1a0942158c2e1030e0aec05f85d5056128d60a38a34865b11442c689ac86070c0c19687e0946b0b0c51a43ab98022b2c63886970755301e3f88344980b04fc0994c038d8a09b2256c4ad1803312406043079a72353435742ff85fe0c1c3f04bff9536386229dc58b08a214ec597857a97fb2b0408049ad8a1626b25fdc7890f160d12146c59b051a292a5fcc14504992fde56889870d152e4656a850908a22a1a27bc51309ed1f8e0c9893287830f0432146538ca62e443f1405b93ea13f2017c05b005e0e0a5fac31b08522c5c2474bf3868e0c743084bf19592042c4564bed9c421d747114bdf895e358c6bb4bdb9c42267c7114b9996c63b1a5bfc44b072d2d5e1cf83950705101e09e848680fb0ffc03e8406895f2aac257479995561e62293caab0a4d213e555884e87b32aac1ec453d955614f2412caab1049153e555854e95ef2b4453e86de93fb142456a48738a5a27f22caced315a6197476e8595111e3b1c4398ec30d7e3bb22c3c5870bc122b6564803d11592ae656a845d09f1241e56a84490a1613e2305c60b15ad22960a284c5091921de2ce824a89a31344269834688af115c56a47e58c5a2dfa3bfcad50a26061c27a475f9a121dfc68546d59c42241c71146af8d4a358a300cad50e1e2f7c49b43cf89a61d7a168c95505a225221e6c5890bc10ee6454863311c10bce56987e517321fba167c987113e25fa0e6c62d120e238a0e3ced3092e3b520d1cee91dd61afc7618892833b3b947738a1b05e503267108e2301920ee2096ca7915cd)))) (q (q (q (ReplayFast.packedGroup 6 0xd0c6698085010601fc1db809f057e250c44188d515a627544bb81530df10dbe1b7837114890a561ba837914890a4614a8291068d33762288537167213f216ecacb15822b8416e8afc99b72b2c5678b5b0cda042c3624c57959e0ba462b4cd9842224ba447cacb0716223c2cd414b81da171c6688343031e08440a54cd79dea1e5a0a9c153096d33560a98562851f0f241474cd3910a03ec4a18343013e3346109807e812b022c04a4007857e001a397c38f0e5d13de0bf84f6998b0b2c06c4cc1857e038a62bcacf0b5a05741314a95959e16b454a4b339a6e2ccc635450f8a1e315a0f3c7950f9a128a003c1e7000d30f62288c3c81af0b2c06b4bab8baa02fc5d54c3d8a6e30f41aa8b3909f91f660a286bb01d612320acc18f042205643ec4c47910a250a5eacacb02122f524dccad302a613144dc4bc984e62f2261ecac90ad2155c2b3869915962b3c4a08cb700da013c18a834282431b9c090406795922c041a1807f00ce2b0c605c5c7076d299e29b8a670cf22f860c783429793051435d4bab83260b945634b9f88a213f25b6c78d10422a124d5c9c513552d5e2b98b9d09992d46565810917552a165b68816848b358c293422b848a08ac2ba45318a622b521d5cac918be0eaa50ace2f10b1259e3d78df88ddf11444b34185959a0b0c0c240c981920d443774a03959a142c0a38a84939f096c35e49a79156280a29fc2c31429129629f84a492db2b3409684510a1630da49cc2090f1a15c2147c28f182924de2c6857a91b7269c4b648c59a8a12ba454c5270a8d213e73b856c8fdf2ab470c47e19cf215b23bfc42117ad165610e88028b0f0b342c3458986da0dac3d6454b92aa24e22a2c5db068913d638d854489df1624660412d997e04b226ac183188d12ae34f8be0870b1a7c34e88cd118a0d120dfc21b037d04b65668ac915aa144c021812d070a13bc46d85e9008626644bf8425121203021c2cacd159204b456a8bef133225fa0e6c0c10d322f2c56541a989aa152a096cad5025a06a45a88ad3197904b66568acd15aa22ac0d481cd0f1a144c49b812d0d322b4c56585210a56229c56785ad1592251421583cb1012057c42742538dd61fba0e6ccad159a2b544558acf0a621c1c28984f50312081c129894d11522e5c564839f0399094e656864d159d06a656a845104a62b4c0d482c79152229c33341a9995a2b5456688ab162e33dc3bf8d6f0a2613d40c4870704a63bd429887bf159e3514103894d1cb639140d488ab0a262e5c45481cd95a6220c0f18c3d0bde16bc50982f3128625543f086eb12d2249c4e789d1039a0b1c45986de835337e43528ce508360fbc6978d3b1aa2359c64a8a9b1e4233fc005884b0c7e2b3428983b516ae21540d48661095a342442d877d09461a9c60587b318d63054700879d0f02324c6218e4f1cce398c73d8e770ada1e0c2ca8e8316c5094e56a88a711522b344558cad19a2144c5a889370c7a1a645658acf040e16b427a81890e0e14ac2908ac9058633141c2884f02be12ac34e8bc902920a9c1298551010a2e7a668ccad15aa2b3c2d681e2999f06045704ccd874a1df2665ce2f1885332672d882e998f057c4044cc58b1210ac28e4cc38b2202441274cc18b062b0265ec5db197932fe4cc82ce8097012c3654c979a5e34dc3cd8c96997b243c1e54cad95aa13b45668ac90586051c0c24c8f9cd239ea62dc34f079530fe697864f182a30cc5584bb9843a0a62447c09b01e9213e56782070cee0e16146838517ad0f0e16d81f183e2001a146cbd70786323a145c28d0516292a3b7c02101361b1a14ccacf05d2179a147cd591ab60a6414743cf9dca0f3c77343cd9a121dbc68543578cba3b743248eed111e0f3217bc013002a0d5a178c8a31771030e17b82f0801f004400780c28a8f213c2a343d987b2151a428c84f10a118fe1ec88508a7f18fc29f44d58c7e135242ccc3f10b1314661f8e54988730fc729447188e2310a1f7c3ef1885149e6be8526988334546204c0d981a2b525bbc8fb16ed23d647a8ad696f3316c5664b0d98a22b5a158c219056114ee29d8ad690eb21d456a497392e62b224d0c01f134125e6010801d16191c36120897882f7116c0bd4033817a00ca34dc70d16f106de0a481b688c3118434d4335910a0cd2222c14908892cd66568ace9033028c59a4307860e2b3a3ccc8190f3132ee26c84db0b8d1f7e565810b0fbd32e62c88bc2996f02144014cb58b1a1322659ce7b1cb6399a192c3250fb9022604486f68107025c0414ab195621e62641cc831dc901d6131807504d531365508c4c996326a40804caf9ac620524c0ce69130132b66a28306991f323c3624b6b9cb6398a3f3c5bb12321f9c1a446678c7a04b2257c667095d23d62c585a30af51c16382859116d523b647a862d11d926ce2c689b299571a9c3cd4ca98f6631bc3534ca793320ee2622c98b08461ba2332c25f0cc9206640986a51031195e3cb86568fcf21e443587e697772eec6204b139c5a3112390cac900861c845894ca5907e205a589c0db0576205a3e3c3c3068d195e2c787930c7e1f1c29f8657094923f62cd87a891f7123c58984888ef318bc472466f91fa1e6226fcee51dce19bc27084df0ef105ee0bd88fa99470ba407e4ca1878a09fe3cc827f10311abe3578ace993f383470a4c9d89be) (ReplayFast.packedGroup 6 0x1bc427a496f85861b1404a81410d75195e0a386f483473b4c7648ed903463bbc32b404d809a2b5a200cad112de1002651cad1014625bc6514ca582be098a651c0a300f6100264bc31f081105e606283470d8a05e2648c4ad108a33fc2518b3498673bb4510c797144127de566870f13ed2f8e64a8d6f0f9e2b3a558cd4515612d36565809d19452a1604283ea94ab2b2c63886971565179622985e4942f2b54224852f09f50e3e566870f0c960e3a0fac1f50f9a2b32356c09f0d5a03f2393cad715321f120f7c1ef0e4d14fe29f8acc92b32b341618a168d03294452a868092732b5c2ea895891fb2b2404882c30d11223e4bf8711914e0f2a353cc5f15922b2c6388697187d02de0a080b703890d5e76a835715a5158e1038ace895f12b44228cff09461df43538c971a5e193c2578c33102913fe54587ce82a724d428984fe800f0d54003404d8b5a15d2003c007009a054c22b8ba282a7001c0268cdb02a5107606283290975054e56480c115a60134410800715ae14dc567815d174e26742f989b91646158c442832b0d322b2c02a82e90b8e2f54080866d018a339c4d4809f013a000c4a481cf0b76054c387841c8bdb05142628488809b1a64565800715ae0134060869d0d3e2b24388845708922d345698acf05d22f540a88a99041218f42f6887f0b420bc45e488fc8e232b2434f869d01821a64565800715ae01342848acf05d22f5465f87a907660eb42cd86c5028a1c4467a85f9119a223c56942dd95ae29e416e488f818a122a3a4c08501c113265e4809487d7051c1f5438b8b422f2216ec8cd0999054656b85f90e91001e564800708a214dc45040cf827e1aea066c13f0685001e34c8acb0716033456782e90f12001c65f804d0a121ea41d683b3041203041e58bd500020d1c0e7815100d609cc13640cd8d322b2c0268cbf0a121ea41c582090b1a2b3c1748cf91792166c5ea80cd019e0dfa003ccbf009a14241c5820908a21a6400387890992161444082dc8993001c56787890f1a142410484510aea13242d585cb05b9220656785d10b5624e2003cacb00aa14243d4818f032a0824228858d0a1e2b3c00382e91792020c44787dc87172b241c5471797c6121a32dc10d021e171c0a284870912136c4fa438b8716114429b88a08107020c1a1438b8b1a1a64565838b08a2013438b8881197e14245f2848b0f5205b42cd85c70cb60302440c04d197e14241c887a88cb72b2c5e582cb0cb5020e6458b010105196e56580550cb632941f6438b8716114438b888087170e2c2288880871732fc0268c9109d217541c58ac90f5220845428acb102e20fc06085cb159e2f540034c9188a214dc28484fc8717114429b88a119f6172c2ea85d10d322b2c02a858d08a201342748cfd0182205c41f8ac91a0232fc67687a919220a2c1d782bf17ce1aec57083ed0cd211ec0a2838b0b3601dc04b85c919d6073a680c207159d33f667d84e90b9617442c6804d05962b2467e8cbf19231ea414586bb0f8205146484cfd840e2b3a67dc4510a6e142427e47d5817a1f5267ccbc90a121ea41d983ad01290b765658acf05d203041e58ac9000233b43d48bd5039e0ebc2cd809d02a2098c2d282dc99eb2b5c26685ed0412295a02ec05d03b533ce2e0826299e318f42664cef8cc2216a676c50307621ea2287c5cb0a1d001e56782e9040e001a675c5530fb9001e1d883b3075a166c36286c90b4a16ac5258ac1000d0a2e1d683b3051533a62c880910846168c2044ce782fe07740ed4ce1941a0d0a3e8c8270fa11eee4f9865f90421b7439542918cbe1eea145c291051512f62d5842f09792bd61658af4871f0e3c3964cdd94961cd41c3404d86aa0132305cad70f1a182a66dcad70f1a334e53e8b56812b1b1404a83468e932a643a44c05840630122f2c3430e8a3012236cad302ba158a026c04d159111ae0b48cda82970ba42f2404d959e052c56b8cdd15322e9c18d831519a6115c22a846b08da1d241048bc90d761b1402686991596013c58085c719c20d0a669cacf062a2ce418d853719a6301434c8acb00aa0ba40278b0106860274336810b0b8e1b143044ce1813a19b2669c20519a5263e139898e99bf1dec3af8bb099bb2b4c2248537159e278434c8acb009e0ba402a8ad302ba0c543a28c0516020d0c04e866d0b8e09cc136498f84ea1be23e8c98f0fa1047e08c811f068d336e09784b2974f2b5c3c68ba699a7073c27c4af597822bd261ec17f120d1d0e3a18ad693c305a409789e08fa329d43e84be195c22f5c15f824e93c32b4c0ae84b691ab035456145ef8c923ba213dc27b149515560c9881686e32b4c76a864913c1073e0ca8be082a7145427c414b86aa114434c8acb15920c540a58b01031e22020a5c6991596052c18a8ac9009e322c228858d00aa30f40e783150d322b2c564804f191633742a98153196e2b3a0e7c57506e201ac07e81cf11010dc618a8acb1592013c6458451068630145674153862a2b2c564804f191611441a18c05159d052e18a869915962b24228814b1602063c440414b88a2220466e869915962b24228858d062a013c645814b187a15d418d8055031e0d0c0358cda82970c5456485cb0ba211442aa85530bde052c580818f1101052e228814b031e22020a5c451062a2b2418d804f02960a5421689a90a6e)) (q (ReplayFast.packedGroup 6 0x5c0008015102e1a7c34e84f50e621cb439581b70a2a2d7c21185e906fd019e07f80dc806301fc2a68569026201fc033832d16aa142c61b8169095615342b48ac90fb2022c1a38085126a12ac00c806d058e0d6c5648035028e142c16181c5006202da163c343010a2b22098c3eb159102de3ea8acb0d3102a61398275051a0efc1e3834680cf0b8c25585670ad22b24033807f0a9a15a4036808b0c09019e58080671592010c45585e919f62422033c067126a32dc56740678ad22b2417184ab0ace2c041b28ac90086144c2b4807f0a9a0b0c05b8b55069613e4171807f015223f45688ac90086144c03382c30ad2153403c83470f7a109434e88cd084229e42ab85cb0ba22d541638a470642218c1c18cad0c7a1c6c1e5813102da1b4c27980e6858f2c4430982c7159e2b4c2908bd686cb0d0c65b8ace80cf01fc56482c305c612ac2b3854d0ad2006400e806d00ce2c040c4835b165d0b8e56586988473144c00c801b183d02a611c8ac90ace1534054807f159202441618699159615a42a68cc30ace028c32b8bbf0c7502a604880a90c7508e656889870c7504be1618bb281df1a7c34e80af8bf2201c1a24081811a2a0203fc0af13320204447878d0d3e01fc2a68b55018203bc2128ac90086144c19083cb12e2232c36f8a4481df2b4c18f8ad114fa2b9434e40af95961a62040c081015e1754564869f00fe0c843c684ab0ace15342ab85690b9617445aa824304b21a6438c8acb0182205c16587b5025e109459b8ad115ee0eec1908425166e2bdc0498365069e010c3c68239115a24d41a180ef0fa904be569878d0e32030456480430a261c840978bce810302bc2ea80810d3e266403f83210f1a15342ab8b550d3232fc31d889f131a26145658ad1084a1a74060837504b21c6440b82cb103a1ed456982e314f60bdc4668aa50dae2a5c547862702be18bc515864313d622143b543758182227c564832107962bb44658ad30a160c7435985c701222a02171cac90a9a2d54285831d0d66171c44b8374815f2b24040869f00fe0c84255854d0b9617445aa883f10762b2c20f8b01015e32fc31d889f131a261456884250d3a19ec44f883b159620f44188b7d15921e3417188090a160c743c389c715a61acc2e3809115011e1e5be878d106220f444f82e31012096441d8acb09ea052424687b915ca26d4569467b87962bb44658ad30a160c7435985c701222a02057c83f16fa20ec565841f15921a7c03f878d0956159c2a685570ad22d5405782430f0e22b444d8ad31532220c52185f90cf51e1e564804310762b2c5808321148a109459b8ad115ee0b0c1dd40af9592010c255883b159620fc20f8b011332223c2128a4516aa153403f883b159620fc4cc888f084a144c564878d0aae15a444d8ad317a60c6c2e38143091a02bc0758ab485c71d1c17187870c4e2e02456c2430086144c5678b3701a20d94568859514fa24d41a18ae50faa2b4c07486df198e098a44dc0430a2601fc3c6854d0aae15a42e585d116aa1b7c3aa8bd3025f171c240812f0f7a13ac25d46df8d660c6c2e3441f959e2b244cc85570ad20d3c036888f0212026c212826900f62a04060408180fe020418f8ad086eb171c255806d068e2c0445640ff883e25da040cb5500fe1a645658ac90956159c2ab856919c22b4c29680ff0ad212ac03f8ac916aa1a646708ad30a5a2b2c190856706ea030453e8081159e05542ca8093010e1b7c1aa8d0086eb24d445040ff89720304190852d113602040098a7d00862aa41ba8321018a0c7c07f80de9553010c289808114fa038411c8677012603ac55486de913724d4289889a9a03166c4594cfd8136098a670ca990dca271c4e283ca949b0d7c67047d78a6e0d5451f40978e3a13e2040c09701011706285840685ef29ec4668a6a80ff01fc45582f715a212ac2a687d7069e0e142e047d7959222ac34c8acb0bd22c043eb84250c251f5e56480431211170609e80f685ef01fc56485670a9a108c17b808d149a102217bc06d0bd2021c34c8acb0b2a2b3a070c5c105ed01fe564807f19fa0e4a03fc0e115a22b245f786991596030425585670ad21f5c1a185c100fd1f5e34e834f1836184a11cc5c10fad03862ea8ad115921a64565869d01821a7c02185130f1a155c2b48b550312282c0708ac915a22fbc453861281c31c6c6308aa5197a057c33b82391a022b24165882101c225b40588b230b8d340640b883f04c603a416180e099fb2b242b3854d197e108c04883fe99f710943094c198a1618425e9ca7b15cd2e062f88a6a8f6b1e341a285f915ca1ed46754b6f934209f41428ae0954b1e341a288cd0dae13d2526c0a101822a02255c4ab15a229340488ac8949b12ac56885670a9a29341898ad0949b0ffc2118ac88caf030456482c315862a941a344ab862a12aa2eec0c1149a2b2224ec831107a12722dec49d1831039e073815f09e912ae5aa85bd0002144c5b784ab16aa31822dec56715a626645648017002a32fc2f48bef111e2d5438c869915961a745de85130f52000434f863d0a9a155c2b485cb0ba22b3c5e98ac90d321c645658017002a17a4021851301822fbc1c98b6f15a6195c16181cd179e270c5c085dd068e1b8c2de4bd38cae0b0c0e68bcf068e0f1c14682a717a619da2dec0030b7933e62978a3e99d7) (ReplayFast.packedGroup 6 0x1e61a88021003203042ea8031159a0284387854d0aae15a403c82cb159e026c362867714ca057c40b843d14b61d943b0896886cf2b4c65f8367133217540188acd15921a6434e80c10d3e1c3c2b385570ad2172c2e88b5500da107c5678371119a037c320834300720e143cf84470d36057c33b84e7000600740858047165e16ec08084ed096222141d1863901ca1db419c883f086e205c21982cb08422b24060869901b62b2c5e785c689cf057c56986c51646138c290877f0f790dc62ea8d6f0062338c0508cf7159a1f3462f869918e22b2434b8a6101fe32fc6fc8e0116aa15342b3841b07de33fc2518d3d1a72354c3d88c95155a1e04005884b0a8e386c429885915a60d9c03685690aae107c5678d450f321e744cc87bf1daa03047418ec30a12192405985ef02160dc45648b550a9a2b4c28485690aae00c456680a10d3202cc2f7810b159e2664060803909ce011c080862514890dc601f8343160e28f418a8e45005e310c08088671dea18945ba888906e10e1660d83848c831a7434f88cd159e00041e5863d088e1a6c0af86770c8229e456480c1000600fc08585bb148a1094622868b064221ac3ee8349110a0b42320c6c5061f0c3c5de46258ec21a64060870f084a2754447879f0dc61a6c21e8a59107e03c446888d30eb117be1a3831b0c21139e76a8ad30c923b0c74187bf0baa35bc0188ce308360fbc56680a10f9a33dc67f84a31a7a2b2434b8c5f0d3231c45308d391aa61ec464a80ff155a32fc6fc8e010f02002c42585471c36214c42c836700722c1c7228c4310ce2dd44448b550ad2155c2a6850901662b3c6a287990f3a3bd41b840b3959e13140aa848d016619da1b8cad30c923b0c76a8a771926393c7348e7b17122b7476e8eed0f2e163c2528c7b0f260dc47638b631cee396c731441f959232dc56743679156184c212835906b6139c56480c10ace2d5420f8109010629141a78367070a2c9220fcac90ace15a403685e90c490a363c6882c82c72b2401f810b01b503fe6488c6a814303fc04980a115a22d540188acd1592013c2b3854d0aae15a42e585d1159e165414683430002195c2f78acf159a2b242ca804f07960d3c1a18163197e19020b1cac9159e16542f4804f06861a640608509062a123c3ee8be5110a058c2e383b7159e0ba44a0822f068e107c0248cb101e117be3028cbf0c810a3656782e90aae15a4036815719f903fe0508ad116aa2b242b3854d0aae15a42e585d101fe00041ac8657051a028456886ed00622b3407f8b551592155c2b485cb0ba21902146c6050a120c540a2848f0fba22140b1865b01821a64567894105d20d1c024810113520b3c07887a9083e064414641a398f6068c44a85ef0f25195e3cf83ca8c8329e41ac80010d3e1a741e588cd088e29ac0af8a990d4203ec567841f015214243d44625996e2b3a07fcac9009e03fa302c31501ed03fe5aa8ac90ace15a407f8acf196e246a050c5670a9a172c2e88b5501be1a7c060869d0bf22b244668ad30846024405b8adb063e142464b848f17e602842068897057e25da255c9990c8110060488ac887772b4c1a380c519a90b8e568831708460ffa078c0f10cd1092e44f89990c7621ec45b87f082d7266431240e99cf22d8a06fc699159615a42a68031159a037c0a48c170dba1b4c2b385cb0ba203a41268bc7159e09d4054806d04e609dc5648595077600041e540e981222b22070c2cb108e092a06fc06715961a62033cac900ce00c456685670a9a155c2b485d5182e108c06f8a5114b603840488401049a0c9c03685e90cee057c5d68699026203041e5800106862b9c5c2803915a603a40768bcf0faa0efc17184e9081205ac1c4441f959e0ba452b4401880209d456744018ad22b2407085670b9617445aa806d0bd22b3c138827304ee02a41dd801106261f7467481610d8a142460743bf95920c4c18c8b01068e171c58d43bb8bd22b242118b0106862e1401c810f0b8e1cd418c838881bf2b24211854d00ce305c2b3856902ce1aec04880df14d629e41ff8ca3062601b45678323959209cc01a40df959202442b3854d0f421e7c60d8acf04e609d4036838501bd059e3c6832281bf2b2421183ff062600d62ca840307fe0d0c0b38347006a037a1b2c2e917a90c9e5ae81318f1a20b441f8268816f0c7c5f240678aae15a409882c702620c9c05b806706c90dd6597834686cb030456480910ace153421183ff02ce171c5c280fe864f2b2404880b70ace153420042e38b8e01b41a38343008e040456742c7815602cc33b413195961a62073c01900ee1b1a05bc0e7016d03fe56785670aae15a465b834300da029413a867681cf039c34f863c816f02dc073c87b114e1fc44918612816f00c456686990d3a0f2c38a82fd02be0d3c5658ac900ce159c2ab85690baa02dc65b8ace816f0d0c05b82cb045e2ad440b40b795920244565807f9592108c01c87ac80cf01fc0188acd016e00042a685570ad217542e585d116aa1a7c06086990d3a0f2c31e8ac915961c5440b82cb1042211c561806708f629e45358a9915a6039c19385c7076d019e1278ac3000218f438a831305fa057c5648ceb159e2b4c13880ff0902019a07fc48f09c612e203fcac910021fe403f40b795920c4c2b3854d0122108c1ff407f8baa00c4566870f0626))) (q (q (ReplayFast.packedGroup 6 0x28121abce5b0f7e398c73d8e7717122d8c3c183568903120426584cf15812ba6565869895cf306c4cc88e093271d0c4c98678956f162c62e8ab70c3e050c1a34ab7863a32724adc03112b51c0656482cb10421c0406c4ab582aa12e2557c72715a51f4e2248ad28f873b744458c328e472dec39140b1884a223a01dcacd007602c43e187d295532b4c29084bf01452a9e25c85b30f892a7e010808094f3229c0b549ff83120d6c4ff4a698292051c315491195aa14245cf47739436094a1bdc9110ee60dea533c2070d7529963bd8c0103e91f260fd87c91259298665d8ac094b3064466742bd857a17824b5c34510f6301a23cc2090f1a11e248dc6a90006196a443c31d0986122a16fc2df15ad1c7e4668c2c8d7317e4393467b8d3223f456542df919a29ec26642858bee190a0bec6b90cf5040e0818ace82e316cc2cf41038402221c56981870a16285c4438ad308920b7c297880b030e1a645658ac903c2246c56482a10a16061c5308ac90d322b2c060801f14ca2b2434c80c11596026c0c3880b110e05f41508a590ba6173c569844902ba0b7c5d3826d050a2b2c564810f020605c438f42858b660a1413e896a94cb2b44211808094c307741a38143008607120f0c1e10092042c01e85df0d95296656984490a1614bc51a81470512246c0ee817882fb03042ea817d1591221e34c80c114b217540c38acb05ca221a52fc34308a630e252cc80b0d3a2b5c34f85f90e4d1bd618b86f494af144c02187bc94a31da421e4a41863a28f615283fc94772b5c2c5844b009928de56985ad08962cf2515c77514ed2836644826294132a643c38b830f8927f61d483a701f927b65b189eb999239e24f0c2090f1a0d7a4dac44b0cf526764bf80c1084a020233dc347018a19ea4bdc5e9087525c656687150e49221e15b888692c716cc0f18ace92b72b54297845d09f525060038acc8c0f18d45218606926f0ba402a81da8daf16b436b49238a161ae2040cac90b8e02041a3491b80422b4c0ae89e1164616b454986d70b4230621afc2c313d9087610d821d06bd23ee0bf8a088dbf12b436f46398b3a18e22b0ca610ac22b32469cac916022f2a2f6c8a5167217b2468ccb515ad231e29589768b6716cc5538ad281632b3401d80b0916f1a94567481186aa2042255c09f095511c62388d0907de106c6728ce3164e342a03dc74f00f516f62de8ad0915b0d5466e489b926e2b5a36bc6d715ad22561118cea903b081c55b47fd955e324207fcaaf01fd1fae5338ad48567231c15947d999f22b52073c02101cd0d961b28aca81bf26f406f40e1904203823ebc52f18791f561aa8cec82b311940ac44f789ee2b522c3c4270b0d06fe0df8ad68fa32904626465988ca086c551457195ae19642b8441d94d22b5a1a9c3d308390c9e1a9832681671c6405947b98fae2b52356c83f0d591ed651b87d088ab115460247b1840a32da1b0c3611419196e32d8e6e83cf079c5dd478797522b5a3c0cad71532297a3bcc01d003207d23bac023003e07d23b5c04501b107061748ae88197123406581c08eb3051c28d84b48e872b5433c8b2109f90e6e284839a8e6b142454347218ada39dc73c87bf1c8e20ba1bdca3b06f5047608e8ad08ddb26ec5d446e386ba1aa236fc775058d1b5e4ce8a9317361f12367ccf115ad1a8654586788d172d5c56b44f59532252a25bc8ab13fa1f2a132c6e30d9e13d2051cad309762c7425b407b90621d343bc407380f601cc1324077814601dc132467b863a23ea32dce71169e25ea065ca9f0195195e568831f11dd11de04680c5091511ce36984470e621caa08ec31307fd01f623b814308e61fac03e8abe822f2cec08e81170189190608488968c73023c12641ef83c207ba312c513160509461038bd704a109be051807704dd15a62e38281158115360608a2e8a3f2b343878bb489e7300c56744ed919a2b5a273ca790999138e56a818f08d2041a21dcad50a1211443e5441f97260d0a20ec0870b29100e4cc8a9911061b321c2ca330a3d0dc62848c1086cf3c7c1ab865d0e862d0c511432786561ff2191ce6910de2dd44448891094a21043cb8eed1dba2b745c48b6b1cf90b8e25187cd17750b1e67b8acd19c61f3464642a78a4214ac560413192b6258c57140df90c22c12018c03115961a62055c67f106e10ec050c7bf1c8d01b6569841d068d019e56786c5068e1aec0558676806b2b4c52182f2806300c456680a10e1e00d4521806700da2004218849500f101b634e8031159a1c3c01a806d0166306c07780670d3e2b94490861281671e7c279406d80ce028401a8a430d3e1a742fc8031159a1c3c2a6814900da1e7c09086f10fca01e64cc8883153216ec4a5406d8796198c07740678d3e1a7401a85f901be2b4201ac07915a22b2421180350122019a01ac07915a22b24211813100da159c2a6809107fe00d418b8323159d00d65648ad1012204c403685670a9a155c2b4824d058e2b3c171803480cf00c45668acf026201b45688ad315921a7434f85670a9a155c2b48b5507fe0c5c01a81550cee03ac25c84e30166233436e806682632b442ea8ac9018200c4566870f0ace15342ab85690212023444b84030596028c03b826902620a9c033883f14ba205a03ccad30baa00c456685570ad226641b38019004201e419386c5159d) (ReplayFast.packedGroup 6 0x2b5411985d51859162664a83d88aaf2ea41ec4233817e0ae43c68ad50a1208cc15485d50c162b4421180910b3a0c7c55e855714121f4c5698b27173a1faa119c63f1bf22b545008cbf113e0ae405f8ad1084602442ce831f0c261a7c5e681630b1222fc34e8785149208ca3f5c8870dfd1f9669e87f68dcf2b545668043140518fe31f86e710a21f942568bba8fcb339420d83ef1a7a1fda373c63f19ca106c1f784f5095a2eea31fc63f07de12b4422463f8c7e181c42882871a7a1b9a391c3a510891b9e256884503ce2eb4671810315a91a1e0c982b90baa030449946819a7a34e4489463f9ade18fc3034287959e35143528b4285070a1c3bc875f0505187618d87a88c0f3514567800b0d4a213227ac00b1a7a212a263cacb18e21a5c0c5448591fe318a071c5c701c511063918acc862f2b4c224832885df220c27a42238e3220ec303405980b22b32009c0131591059e52187e4824318bc5718a3911d503be378844680cf081c5e440139532004c4cc8af101de223c212822301822a645788699002603bc4cc888f084a24545688ad500ce059c04881208447245419088ee82432454568858b0642114452083fd083202dc56583470b8e2c6a033c56f0aba2a64578801301de2664447891515a2162c21283210d322b2c060809114c6290420c81210036019a090c3470b8e2c6a009cad508a2220c0098a990446090c12c879f138e26644018ae505de114401884b70c260d3c4cc8af108a200c425b84250f3e088c1218ae5122e17a409042ef94861c6c44a86f115e605244f48a07098e0bbc30e848d0fca1212090c79f0446090c57289c71006114444180310242290c18487eb15a2015c18b884707fd0c2615583088243271c3cf845100621b9c090819713261a1c22041218dce271c228803102420bf456682ef0a1623ec340481594861254218834887db20541a140f187da26a407848d588b62c92401c5a116bd1b962e380d111a901e618f8b18802726640098ad115320d3434f807912fe2bc44a1891515ca1e7c077456b959601545a640798d322b2c0098ad115320d3434f85f90dca2b3c00a800d19160214401855117ca15ac5428acd0e1e306c521879f0d361bc43f280788ad72b2c00a800d19160214401856b096d250e578891712fd004e4cc8883001a004c2d18a990182250c04f8cd0950b00540068c8b15092f960188ad4825f04bc1618141068e171c5f24c9181d61aea0d1cec31d8e27bc3cb858f03461292646cc8701952ede4198bb694bf24d40ad8a5e991324d452f4c8782d2121a023cacb068e171c023810098bb081c4d84c4d8062336a622c41907f930f6010801905721b1404582010f8130e656580bf05c22f525cec717028a2e740758490986b01140218724980f301c56b4b31828a1b1459849eb9c8e20cc4f542ab8556238256ccad9192521de048887698672b5c2c6844b040e0132339cacb017e171c33946a195aa17543504c278b2215f62bb803108ba15f2073cac90d322b2c0608acf179a07345a980e7059620fc387881689ff175427f481b99262c4c612881a95870244561451d88560b3428e4c0198022b4232bcad10846195a5cec5a114f630bc12448e5802a0c5463147238e461ca2458c8b1117a2392381c2c30e0525c656b860b173a309a310c5f915ad165e048859684430d4c37940c7959a09041108a330c4225c2044c0c70111307e2d98a990ae1044664381111909306618f850908921c5c308859b181d304613c8ace8c370b84296842f0b62186a44dcad515ae114444d40f995aa0d5407c4c0788ba0c92602c31b068d1f0e56e87c28dfb2b3c2d686fc980705045334c01884620525f2c03d01c52efe2d98cf2977b02a43e04bb394862b4a5d6ccf70f9a0cf25d4c7f71929155e2d985570f8915de2bb8b550ae92cde56a8b3716aa1ee2119cad3046602ba5cfc5210a562b8235bc4490d6d268e4d489a301e91b7e36f87b28ab7115c2d9855b083926ee43f8c068dc71b8c32d450598e22b2c56486970a090ee64418a43077104c60988e6e8fdb220c3f641679376059a194cad30652130c0514b9393aa2a02486cad107a624325c5c46519b121562c6844b0af1214e4298855184a38625c1c9a310fa306c470477d895a1df2357cad50a2613e219fc6af18d50cf667f84a2865f0cfc197833d15c50996111824304b21e7c13247dd86b21f724c9c53113252e064dd872696fb16745e44b7b86b62c620b2c69d0d3e1c444b5406380c6171c0b283fc936b0084011801d0b1626d23e4c0db0f7a1f223a9cb5b0ea5276e04989da96bf2a6453547578a6214bc387875696bb06244834b5997ea1b125abc99910f6250a438c87110ba301a5a1cd511acd2cee56b8219064929963af8a649313351433acd2f0d4a19d24c1c9891306192a59bcad50a6e0d5427b4b2796b22b3a155c2ab11d50c9656b85ad0ae10c46188832496430d1435580de902b2b4404885910239204e56b879f0e4d1f4e22b87270fa51fce40986a5102918261398608826304c473847b7959a051c0dd428385061edc3f9403595a61dcc3758035091d2c163ae8a24960714c427d4af7917622e439248dd8846010c46e441595a2164c20a83fc95db17e45044aa397162b52509c139186928162c58397063e284c24844cf827e2a8a265cacd1042)) (q (ReplayFast.packedGroup 6 0x3b0c31e8f1f135e04246418e8306462dd44d58e4716891f0e41980d51cfa15b62b685430f850c5e569852d062d090e3fd802b004a0d2c121836715a20b7434e436796be2b22121c02500562b240168847159200ac012824316be3912121c7bf1cb6090c0cd8d6f03122b344108d2f032a338c20d8bad1a6e1f3467b877d14821ff43fb8c950d321a9c70188711c9e398c73b8ae31d86066c6b7818919c6106c5668195175a1ff44108d2f0fee32541b48d370f9a33dc3be8a4110a61a643538e0310e22c4c3df8e5b10b6150c2b683671d062d8a423cad1108e2c1c66284250c752d7e42384231989090e0cd8d6f03122b344108d2f032a338c20d8bad1a6e1f3467b877d14821a643538e03005600943618ad90486327a1b3cef506cd2d1676180d510662d8c73e8ec71935090e0cd8d6f03122b344108d2f032a338c20d8bad1a6e1f3467b877d14821ff43fb8c950d321a9c70188711c8a2d14665836910a62c4c1a58ef516be1ae41218257161d2d7e5688e451e3e2d7c4c3863a96bf2b4c3248ec31bf21e7440d8e4f1d060c8a557c45708922aba43ec6b90d390aae43e82aa8297052c5674269907e09a25aec0130d152d664108af4969b2b2c05e80468e3f1c7c56b4b4b8042007c00c82cb104202545644b41969607d2422ce0110892cee16181470a160a260bf8288942f2b24565869718be31c46b78acd0f9a338c3cc8d4493ef2b3441089f68a2b145450b41118222153a59cce030f392cd62858c3693d717a40fc40d5976e27aa069c0d501a60e22594cad1010e0ff2430c86111952c665678c4b09e52c4e50a89dd10b124c62568bad19c912d61a18931027e12d257dc7cd199a31f2579c27317f12bb656c83568f932b2416180430a361f22472ccf711c90c8e76a832295cb299463e4ae39cf6399c55fcccb115227766128e148cd71ecc60a461d9596027402a85c7017619aa26dc3ad0c390e0e525838285030a0426d89dc85cf20ec38782e68e6b112429683550e691d2656482b90e912a9e0a486dd0b16305a1c5cad308920c5c062834702aa28dc59e8aa7184208243c6838a83f302a40fc4abd84ea03145ac4a098892122a256c4ad09463104594877c847f08fc12380d889a7134c50443579c8a2b447278e6910de0d5a556c6b30bdd2a6e4cc8308949316942d58a4a82f31da40bc4a4199562f7c40e8a398d4a2452504cb63123639da500c4a3144e0e924decc7d144e1eca4d0c59d1785117e22f832b14392506569852d0145138e56a852f09c51ee656a87b91281264e4de89bf07951bf610d86fc92f72b5c10e8a3a92d720fc40a49618b46250a32fc65f159925763fe87f684fb0b6c13e809b04d1256e56b85d516751fa63f4896112ba0d224a1c5ad040e309a499c77d18f9245e608870a922b350c63e48ff91560d544cc82aa8913123459c848891f7304c38b8abe8c23320c4458891094a21043cb8eed1dba3b4c225861091df2b3c6a286a51a9a0912475c78d00620b7a1d2c3a5094631045948ccc91cb1c8c67f8c41175a339466648c58f2a32043e68ce486d321241b445898f361ff442587f70b11062e391818a915338c462148959c62314242cce3110b120a67178c50904b2094589453d8a7a20a2429caad10a521c65568e1a90ab2a6c42948459536386a293cd650a4d20766b28c6a88e311c469d480388e234f2005c47100150fbe1f78d3a8ffb0fbc69e479b87de002a2b0c5610f351ece2b087b28f2b158469c44ad895a1e523f9c4ad10890e961d2879480f720f403d47eb86aa30623f2c871068915563fe87f2832f065c2aa47d795da2b5a3c2c25917051ae635c8ad68ee7290456846ef92f62b52376cc1b12d504a63fe88c481f704a407d8499091d1b9e3778ad48d031bb456b464596ba2b52320cb8115ad182e42a8ad689cf139c56b46098c122b3a303c95b15a9133e10184ce8aef190456445578ee62b4a282c25705b913d6225881c898f2bec56443d98aee2b5a1b6c01111c909964e18264860f1f5c56a42c7813e1fb2119c233058e079c56b869915962eac56a42e391862304392423398be1a646b784ad108a0fbc26382e304650b1e256884507de33dc67f82e309ea0b1c060836d145e2b42163c2c70d0222a41838d4486db18fc65f8df886d72b2c63886970c89037e45180de846713d4119428399fe0a0c251407780ee26820f3c1e706d61c3c256884507de35bc62f8b6d098e181c171823286d70dac2568bba86d7339420d83ef03ce35bc27a83d9192a1a0434c8ce5159631c434b8c5f0ac10da6425855683cf079c565869884670f643f28c94842b0d6410a41e795aa079c11980bf0c7e37e42e985cf054214145a0836906d60db406d84570d3e1a742fc88cd15a6120424545058a0a08cc22b869f0d3a17e4569852f0a122a1a282ccf708e21b9c34c8c71074a21145d684f50a0a1a04454869918e20e944228bad060e35120f3c60b0f0a338c20d83ef0d3231c41d281e71a7a13d456a81930fee151c5f1478595aa040a305c6e70c162b5467b84710dce061c34c8c71074a21145d684f51a7a1fdc2a38be28c1733dc2388ce308362eb427a869918e20e9416386810a8e149c59a42338dce1a6463883a5108a0fbc56a8acf1a8a181c119818703262eb4305423384661f3a305c2c71a7a1fdc18388a88467) (ReplayFast.packedGroup 6 0x1a946fc8ec3032a062456687cd033635bc67b8ce31a5e153c4198e7d1d06150c77a8b4486470bc4012802d15a22c1c56442f9959e3514352866e85e332fc02382f100560094016840115921a645658423148a1eb42c584510a1202dc18f806301a50bd62c684c885e332fc56842a5876a332a125c6a5166503ce3e68c81048503467418ef501e6391c0cd8d6f0312338c20d8acd032a2eb43fe87cd19ee1df46408913192a002c42585470486214c330802d004a2b440688f211daa2b4c023802b0e3a396c5648b070f5e35bc671841b159a2eb43fe87cd19ee1df46408913192a1924761824b10e2380c07386988497332c733886f16ea22245108eed1dba2b745c48e7b15922c1c2288acd1cde39c44af896513e6142436180fd072d090e6b78acf1a8a068e6a681798d4a2f7a07ec14900b103ce0c48ce308362b340ca8bad0ffa1f3467b877d1902244c005884b033635bc64a854701a23c84012802d1dea32fc7418ac91bf22c1c42a8e450cc21a647228c5f15922b343e68d6f19c62b2c63880e70d2e03fc70088710f3a22a457640d581aa2d8a073ca17159d0346567818919c6106c5668195175a1ff43e68cf70efa3204489800b1096066c6b78c950a8e2b24023802b004a00b438e8699159631c434b8ad318be00c456687cd1ade338c07f885301a210fc56680e7197e18ec56887f90b160b8c0a48c1681cf20ec569883f100216b41038755006213d42c68ac9160e14242288011001a2444073852b0bde00740798b4d084210cc1ea84350b6e0f5a068c7cd18be35bc07f8e8315922b4c3248ed51d860a3461f82070b1a380c5e488711626034440b8b4b17da05e4569852d01f905e67068e1506ce324c5688e45112a393c3df8cbf1cd2219c6fc8e7b16ea313c5c4888901aa2b745b18edd1dea396c18581a281fb00c448840d19592081c2c68bc9069618f452e86991596034421288a70c2503465648a450b8e0c5c1258b1e808f066c0c48ad704861c740238ac90d3a205c012802d069603441e5817905ba03f45838ad082f33a0c0cd80471ade0624566819519c6106c5d687fd0fee32542c48cf70d3231c43e68c5f15962b2434b80ff10a62b3c50b8e0310e22c4c78f8025005a0d2c0bc8243008e0d2c43e81890e3a2b4c2248cbf0c762b441718149157505e66fc8b070f3a206c44a887d1dea0d5a07ecacd146611ca079c9af148903460cd8d6f03122b340ca8ce308362eb43fe8ad704861fdc64a858919ee1c7434c8c710f9a011c62f8acb15921a5c07f8853159e285c70188711626205c78f802b0052009401680d108ae27144e082f915a63b547618ef50c9205e44538831107a03f418b82a50722275465f80f315a10a9641f8bd515961ab45a682a516ad03f63d78ad30c923c7c7068e15192622544cc864301fa391c7278e83064505e66fc8b070f3a206c5688e45112a393c734886f1cb61efc17840d1914e09640cd8d6f03122b340ca8ce308362eb43fe8ad704861fdc64a858919ee1c7434c8c710f9a011c62f8acb15921a5c07f8853159e285c701887116261a7478f802b005a0d2c0688e0d1c2a05e43d78ef5192620a443e86ed10c22b4c3248ec310be391c7278e83064505e60ca8cf703362b5c38e82430d3206245668acf008e285c6718c710f9a317c6b78acb15921a5c07f8e03069600b4014802b08362eb43fe87f7192a21c42c48853162603447068e150f8a133419d88a704b2205c418883d107e351478f80251bf22b6444a8179159214145838ad082f305e45838a7d14ea391469786291c9e1a944f8853d1cd2042c084886f05ea201c25589211346223a178ce631cf639dc2b642a58b662cf207ec8f311e22b5c3da862f0c4e29bc2b940f38a1203b618f838881a32b5c26685a104b21a64564869d102e20fc5678bd510fa21ec376832101a22b4c49282f10fd62b42068cad30a5a0e2c28483b30f51011e56b834b008e18f4453886115ae0d2c023863d114e00940168ac918462b442118ac4808f0d2c56b819b0c7a00b40128029005606245668ce3032a33dc6b7841b175a1ff43fb8c950b121e3434c8c71199a1f346408d2f1482214c56786a51a8a31f460a8e0310e22c4c0238df90f3a206c44a88a70a121e7c3d0820915963c7c5648c5f13e22c1c088810b021239147288e6910de03440858509159e0d2c4ea80f301da2c7c1bf86c709e60c8458e82a481a30bd44e2880709560c8407e837f0f522f9c17680d108562ef217acc831d863b5477a87c2854b02bc569417995a22c1c564404783122b5c121878d0e3a1a64567834b0c7a0824565802b005200944518ac913e226bc0848825108e011c0bc82a5138a228c33842a588462b420bccad70d322b2c5678209069618f43c68ac9004a00a401588a313e2271433882a4808f2b243c6834b0c7a1e7c3d08209159a2b4c18b852d008e0e2c1ae814516fa294c17a817915a222bc5fb805912aa111422184390dc10a965688b7d0b8e0c7453182a515322bc2423c8a3135227544bf8987119e2b442ce8b7d0b8e0c5c3b98a9910fe252a412c19b1ade2b5c3c6819519ee0624671869918e2333456687cd08362eb46408d2f14822b3c3528d4518fa30547018acb15921a5c62f847d0ffa1fdc64a88711c1a209444a858910a62c4c3d78aab1ca239a4437834b1dea))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf22efc03f0bbe289247fcad1011a09bc1fe48b990fe129229ccad30a5e057459182e90776012432181db117222ec0f744199096398c5ba884d083101de1d28a2700ed10664448b8915f10bee568894b0d9a03c429c82fb15a2023420c840485f718dc47485f706ba0d1c20982fa91e73b4c4528af891df163c473c88d114a192476948cf9d8e21a2449ce0d10ae259c42a455f9cee157a445c8931dd5197632e888a915f197476f48a595ba222a434cadd1dbd21367348e7c9097399c4344849909221323cdc79b1095002e005884a91233c7c44848439e3e210a420cf1f1081228e7908890913b3c84421487f9e4221023a8c68b0ea121f64dd834490df006c5984143840a050a314c0210c5101c60388ace815b02b45674435886a2b523c2c451155d173e12b8784884f173c21345878b96161a3caca0d159d09f613e8ace88bf117c5694735949e2b5237ec6fd159d158639a8ad4899f1dec2b0444f889e133a282c2410a090a9615287f48ef712b43ca423b847612e229ecc7119c60e9462f853c8e5711d407f414382861634161808504e60952314c0190adb0b0c0a384158116105229ccacb0216012407844a3810a1bfa20ac2070b1a319a1b2cad30a7215b20c5c04916a2031203bc18b094501ce039894700ed0a66330886681db146c0764071813a01c42e1423b8b66311c05141e182fe0ba40f042218d3203045ea41958b36292c046841482af23f4568412786ca0d1a03ac07515a903ae567815d177101d603a8ad70f1a29ec26685e313860f2a03ac15715a601d4574852f08ba28fc1ac804f01d601d40ab8ad308ba0fb44cc897f084a0304021890881d72e2c1a1407580ea2b3a02fce0d1bf2017a03ac15715d201d40ab8ad30a5e11743078ae9040e16b40ae82990cee073c093823b0af901d61038ad30a5e11742d6815d16461eac1748acd0cee01d414c80eb0e1e0d1c02481db0ed2197c28684350bd208d432c4157832a19bc56b8b37032a18a43bd8acd0e1e19bc56b8537159a001c5688acf04420d5427c850d06a6013c36e88210e56176c3b489370796055c4ca477b8c520654566800715a219bc56b8acf06a6073c00085db079518a6565869887db22ac3ec438d96e20e3431442c784b61b8a0caccbd032909b620c85ae832b2b443378ad70ef62b3c1a981950382013c5aa820707da055c09982350cee09b42d982c687db2b4421185a307d91dee565869880bf04443bd805e90c32b2c34c4195832a220c4cc88610cde2b5c455843a90c3290c470485f98e22b2c36a8110908f0c7c5bd452591c62e5c47345078a02149427d44278a0e166421382bc904b2b5c2c688249053317c52a482595ae15d411586051915201e5728c148b0f14442c3427f878a0f2413f47f994ee31d213dc27b0b3511d63bd875f08e9119641489dd1129053e232814e8f8716343e185ee8feb38343f785448fd3380c70a8ad88f871634452479d92ce2aaa3c9c25b189d1b566ad8c111ab10976011802117d9096e12d825d0da90986130829b0da91dbe00c801b17d91db609385f2832b065456b8a7b0f1a13342f189c307951d465698573089216cc59145459996259c222447597d607d20cac195040e2b3a1eacad5009e1bcc1ea444384be096c3544195832a110c48785450d39110e56a8ad3087214bc22e871d02fe064c5668acf0b5a1eac23a8ad508ba2b3c0ae84e3053217a4221447595962db423a85788e97220c47f4195832a2b545688ac90cde220c5678c070c6a2b2c1108c1f0ea21d2c17944798086108c18f88dd167e30a20cacad515a610e42718ad1159e05fc5668821032a168c22e84790e9a065a370cac101e11af665581788d5b206c72746a399fe2802338c3531499068e6a281a3159d18ce30185af0ed90796391895d0c5e0794671879511dd151631985448443013c110466f8f1a2f4a334c7f50fd118be64088ee86830d0462446119c8e332a2dbcc931129164e2c9848e8adb26e4036453d82f21e546a642a58fde0a92222ce01088913265678df917fe2afc0bc8e00834732040d14473990232aa22dc41303e911164388abe88872b5428487ca88732b5422e86a2886b14bc55c43d788b6101a1eac5e9162d0e4663d8ef50f250e2e4df892886af2b4418f858b07fd02b610c80ac85ab2b2c04d81090cd10a4656882d505210d2e212897e867709bc5a94323959e00643b742f1913a2182068cacd068624d44ac405f8f6630546fc8c4f1456153a023c59d192d00b60628a0880572b24021851314ae017c1c0402983360624566819519c6106c5d687fd0fee33dc005884b1ade32542a382f11bf22154014883b18e233340798e0110e22c4c023832301a23b0c012802d1dea2b240738b070f3a391474188a915b2393c734886f16ea3a0c7618e5b0f7e398c73d8e7717122d8c56e8ec714463c840094029808e11441918acf1a8a16340cd8189159a0654671841b175a1ff43fb8cf70016212c6b78c950a8e0bc46fc88550a120344761802b00520094016834b0e3a1a640098ac907562b2c63880e71e422c1c0798e030f3a39144388b1311522b647278e6910de0cec4168bfb1dea3a0c5ba8a43092a229c21886bd13e239ec4d781091712320c56e888b0c22288418d8eed0b8e3b744528ed2867700b40128ac9160e391434b8f2118be) (ReplayFast.packedGroup 6 0x255c2d7882481bb081c76187f513222e240468ec716ca398c7278c931c421dbc12d80a909be2a54479408d9d8621a202ecad51596013c2848055000e2b3c22880731106266425b843b06b2242c06080130afe0174671817f02f62c0c083850701ba0f5202ec05500e6266403a8ad508a212dc4bf8acb159e004c72d804f08760d64485808d0d2e31c462f80771a8a32fc6fc8e830466001c70688831dea3b0c1d5877b03ca3534449866103c61a1c32685b30b5e35bc1218ed30d9a255c2648e0116a638545ed819d00b903764708535013a18dc336810d021e2b04407851c811b391435885af0ae101ce5658ad500aa2b4c2248acf05d205740468ad70f1a29f40608a9308da01cc02a8ad515962b4c22487b9159e023456b852f0a121e340608a7d152605743a88ba70be611b426285c701ba013c07e882100ea015456a8acb15a632fc22487b9159e023456b878d14fa2a4c23684c501ba396c63887230d2e317c03b895d1a8a38341198df91d06192476a8ef50f7e3b0c0c9817f0e3a13c46b78c950a7a224c5ff8e011626385442d8b751112224425288410f2e3bb460e8b8913221fd42328e451926108c56280e514ed03f627c8359066a179419c8437066e1764565809d0296085c08281d70bae07fc2194073959a078402183ed018a184c4c5807281cb011436c40dd82ba0ba428484490a5e041c27e818f0bd202743ca408d959e2b4c5658ad501d603945698acb15aa26642248acf0a5e1eac26284c30b8e16b40ae82e91042023410487890f4a02c401f80c11489023602a8ad515a6112465f850915962b3c02780c1011a2b4c56580eb01ba2b54224852f0c1e22143d584c505d2142402a87b9032e13c40e781d10e9a1d3c18a82d50a4a1d743d4408d886a0d6404640e5959a05ec2f4830681bb138c377408d81d6242c1a1813f026501ee33186ec80e3162c64b40618a362ab202ecc730831015634c8055159a055c565405b803e2a7a02cc01f0042267202ac69911de015434f805880ab01545688423063e2b4c565805b05ca2b540c98acf0bbe057429788ef0f1a1e14284805d0b422a4c3d282a909f50176477805b00aa2b4c56a852f00ea1e343c2850915a20c7c2118acb05ca064c56785df08ee030424787170986171c27d82a1076d016e569807515a2015418f842311de1e3456a87850a5e2b3c0e0805b06aa0ca41cd82210fd605c41dd405b95a62b3c0ae88ef0f1a070456a852f0a121e145658ad100ba2b442ce88ef0f1a2b54060818f159e0704569807500aa14243c28ad1063e108c5658487091e1c5c26185c700b617a458a823d112d017627d860709f203041ac80610b421664549875108da13142e380e5066e17642eb81d500b9018645588ef0f1a070403a85090f0a2b4418f8acb091e0a343a6874f00b605ac62d85e880bb062c080405b95a2108c0438b2915b60ffc40c807080ab23bc02a869f00b31a740ed40559596017456a853711de1e343c28ad115a62b3c0e0815d018201540c984270c3624dc03d87df03d601844d4842d013e25dc11d405595aa23bc3c6878500ba14dc5678ad1114201d44108acb0f1a1e1429b805515a61c3c0e080c117aa0ca40ae8ce70d3e205c34e8059039e187402d84c509d21ce407e861e80f72f541948ad3159601541b280c5068e16cc2d380a303d22214370405980020d14368873900b1016e3c68acb15a614dc0608785065207042b5861d013a10bc2168b3d098a2bf42d380a3021a0e6402d405d91de017434f81ee80bb2b5403d819310422b3c0e089991596227c0608ad108462b4c02e8019003e00841a8808d0212225c16a8081098e0a8431b80450a2a203439282eb0da217dc1e5887b11d101760818acf15a6057456a852f00ea2b4403d8427032623bc3c6882103822664565889f0182108c3c2880d04de174c150805d15a614bc06280a308da22142d985a70d9a167c14285011582036c06e804507c62dda137cacb15aa01ec56781930f9d07be34e81db80261f5a081cacf15a6057456a8ad100f6109c477878d03822b2c06084230f0a040c0468109112e101414e82b5081a09bc2d88a9312ee1e9a081c89f11de266403a878d15aa1e1456884231596030456781c100f62b4c0ae852f0326040c2e982a100ba2b4c2978acb15a20314051846d110a16cc2d386cd0b3e0bec087810d13ea0a12081cad500f6227c47789990f1a1e1456884231596030456788210382040c406863b15a605742978427032614542ff804903b61da40f78059117614e22ffcad30a5e227c5658ad1018a028c23688850b66169c2d8859f0a0e2b0417d405d935e012402e80da850b2fcc1ae82848a731b44321887b079501ee477869f00f6004c34e87d680f723bc3c685ff0a722a3c03d453991de2b5456788210f1a1e140e089250a7215cc53889288f4f14243d3453995a6057429789991596227c56884230aa20d4c02b855d0ade183c0e7863b110a14e418f88fe8a731c3c29c492591de1e342ff8925151e01ea492c8ef124a1e342b98a71125101ee44f899910421c3c03d881692531e344108999113e17fc387807b102d24964778acf15a22b54009894315a523be492869890d321a44f7879710fe23bc25242438ef6090a492cacb15ae01d456a845115a2195c284831f009e2c942d14921944e)) (q (ReplayFast.packedGroup 6 0x1e9630f8c4f1712146c60e8e630be602843d2441983a233dc55984188f9f266444f898712fd1ee656b845d12b51eae63888e519ee295420c47a79d8619240ca44198832287c63447a5936e166477483910949121624283448f4716dc65085248233046405c479d91ca33dc5668ce30f9a33346344797971206565ba81948f2b1efc64744758d3e17e20a1cce308362b344c8861f1cde39c45a789cb12ca11d40a1444b99a62b5a21ac8c3116a25fa202cbff054a272c2b9840516ea1dbc12d843503290cae1958a4c880b16045ba8c73080a0652131cacf05c212ac131403588a2162c225803515351e4e42b885504ba0984532862e8f1f1144551445388a624d45094195983a22940ca477b9c1a1fbc29e45ff84ba09841498806832b17cc2ff81948ea31d44252476b97121daa3afcb650f06326444685d30ebe129213fcc7304fe090a3b5c75103510b961218c7305ca30523afc8410ea717cc3078735136d1d4639c884084bf39141218e6304bd1d3e774873511151d36731884d17121e0c5b2865d1932193239ccc1d0be51cd60f08ec2801711c4005472b9006002a392c15710051be630a8802851f16dc1e2828e8d37338c34d46e388e605e448a881c852709743b78292851f16dc14786388dc3396c36a461f93220e1c3df861e8dab145c1c38e630e411b46055882f0ef21d7c371883684bf391412f46bd93361f42357c2230d211a8e04f89fc877326641dc453d9c1a14f42b5865392ce272a31cce0d18ee18e217fc65305fe0d22216cd45159e16dc21686388897112c192445b8ae633bc2228e6f1ce22d3c22d81a28d3702ac10b468796721ab2336c7bf0a69097e336825f03ad090e70682428cdb39145688b65139e075e70681d68cc7192476989b68cc31ddc5b0843089a7307444685d7094a21fc2f9860f1dce272426989b68cab13544b0464d8be617dc45c46398b6e259c29246298a2e259c28d461f9c8e31ca30ec9b70c1d181e77486068b03396c2c0461b88e60ad2294c7f300ee1ff43cd852910a2325442a8cef0ae639bc7388b4f088a259439541db9a5e076a23ec1291562380c23e41578fe6055c0e8461591ca1c8c351458f9dde163a307ceef19ad181e77787a28bff3bb442145f79dda22722f9ceed19ad177e7648ed88bb3380c43845d79dea228a2e9cef51121166677a88388b0b2854425458190b2212a2b9c661109515ae50a885a8a7b216442d4537942a219a29ac85910cd14a63bd89128a4f320448945259036225228dc81b1ca1145e6498e5089d31dac56441db89d2076a0a8c15115ad016600c805886070c0c4c743ed87da2b5a011c02310dd145618186f88a0f2a644b14307860e2b5a082c105159d016e00c805a8a0326f436f436b86d62b2c63886970ef513a603b88c489c7151c44944cf992a0da444944c987ee25b2263ca6d151e29aa25fc9350d5d10d621a8b88878f09f44bb408987a602220f6c529078e07b2253c62d11c504b60968935020d09a61348752891b2b5428989350e6910b62168798883b2b5c4e0841c881f103c2a742fb80320bea242c78f0d35120e100828488ff229c611407780ee074223bc4490d5d0b5616a879888db1a7c30a44658c6e03c2227ccf70a9d10be56b842f0f8910d63718990885f2e6c2b9442d84ba0984532440f881e313a213cccb088a09741308c6f034510663bd8d4c81432d9405083d4882f2e7c3a1440f84ba31ba202c38717110ffe2c085a507b10fb647c832487ab20cc4f6438796d62132039c84f00e61f821c2c0c10fc50d9628d8bf4866f24743f8432988922aea081cd2f159e351435281031829054631e815083db12fc28b81ec805b142401642c79a5e338c2678bdf116d04563b782c682273b9477384d7190613740898114811b3b0c77a808d1d062e62180c30115a90c0e284835506360eb41c3404187660102180c52d120d0bfe18182ff15a621e41808a18860f29bc546426f8caa2b5a08ac11515c103b667b826e8083010407642fb959e0b84100801f00422c9c58e8b1885d71284253848c85cb09746544285979e0a1216ac25d04c231ba15ece0d192a2ffc2a28bdf0da90ad61228a390a4d0a165938bec850726943e8426f959a338c3e6893284871fa4727423d8332113a11dc2750c7108b611688ae842f3b2445741ef9cde0f6c0f741ff9cde39c42078417173d07be56686a90dc60e145da41db959e076c35e8a1f099d07a6706879d0a9d0796452888d0d7e3b520f0c64916e5032e18e80ca80e701cc37141df96ca286c27087f883b705e456741d796ca03a45a78c79105d07463f98930839f200c3fb41c183be07120cbc3b3181d065642084a4831f2b2c6388697099d062e2c282bc81fb120c07e417b948a2da4577416b989e20ca0abc9210959050e19e8b32820b35144ae82831685040e63e8b41137903f623f87a881cb2b542ea8ad5032610e206ec5a3083d01d6568831f08460652039c793105d0176417855e80ab1a6402a807319b606e45678ad500ea1144565804f00ba05fc3148b35167612140a18c0480bb2b5402a80071c1a01d465f8df900ba17546b78c710e462b2c34b8c5f00ee257464a8bff0466224c2e885cb00e631346a28e83009e2b3c174845113323bd43df8ec30a7a38045898e1508aa396c42d8b7501ba391418f8ce90b46) (ReplayFast.packedGroup 6 0x8ac1368bec852f26445c4823e850b2b5c228831f1476127c3ee890a84c71e34009844a848f2b545698c330cae37e400282331ade01545668cf719c6106c5d681cf192a21547068bff0d3231c40bc89cb15961a5c62f842d0cda2b4c12386491d863b543df82631cb62642131c5431112098c01885d3094a21042f98c1d1d062e22131c24715a619247618ed51286174c741876a848f2b4c56a869f0d3a250c38f423f9cc61d3435f808c847b039c343423587622b5c21186510a1e02442d585a514922b046604171800a1e3456984490a5a0d54211828d0d321a7c060883f0d3a2f5447587eb063e0e6c0b84219887e2b4a10ac3b9124e1bb20fdc7270d3a11d20f2c4d3183a3b940f2864c83cf079c1c94073959a1c3c5b68e5b0f1a1a7c34e80e700e61e0c44482df0ba63b0c3a841e7862612320cdcc7703330ed4639419595a6131455a40b387fe2b5a056c78f15a9018601c838880472b54281852109f9003e0b98ae0800b00143c6800f14fa008c5ae400f959e2b5428480050f1a008c0078bd315a20c7c3c2829706aa1c5c247819708461a6461c834702de298a007c023000a1e340078a7d16b9003e011803515aa00143c68bd30a121e144cc888315320a0c5218ad108460c7c2cf800f091e121c38b81490166223c03085570cf62b343878821080e01ec61a81b710560ccc0568195065e0bba0cacad108461a2c048855d06ad02b60028ad500461e345e98509063e1e1454c859f1486123c01a800f00c219ec2438195159e12ac1708a4315aa0a74150829f04c6329455180a5015a11b20cac023148600143c68bd30f0a0c7c2848a990b3e123c44185571332121c0a480b3111e1c5c211803505060304566870f1042101c03d8c35036e20ac19981950be20cc4321857711561d020cac78d16b901ee18f8ac5144a22ac1e04061959e2b5424b849b09422a1c10a8262806b2b2c34c402380462b5401a8043140500d656a8023159e001402a869915960ac43c68ad3030e065403d80bf089228bc0cc8e4503ce33dc63888e5039e1f3462f8a550c5e224c53e8a931c1a3a0c3df8cbf1bf22ffc03089a70552396c6778035171226441428cca80c32b4c01182bb00861a6456580bf0c2610940fd80608333001434f8518832b2b54296835508ed01ee0118ad10d322b2c15d80910d11008e567800515a61a645658ad5004601ec17085ad0a1211742ea80bf05f62b1c11e8c5d0f86066c02b803f02161d241a1407b832a2b4c0118acf159a2b54002869f0d322b2c17085ad043211742ea80bf0e1e0ae45e7807b09fe066402b85c71616091c1db407b869a02742f380850dee23342e1815f0aa208d4404807b154906662ea80bf05c22b1c0cc845d09fe17a402b830e832b2b4c0118ad1159e001434c8acb15aa0d4c4a1805709fd008e5698561000a079c02a8cf719c6106c56687cd067a200c34c8c71199a149c11f8c5f0c5e224c7068ba70b662b2c34b8ed515a63a0c65f869f1bf22b3c6a28bff0aaa272c28c8ec30c9206540028ad3159a08fc34f80550d322b2c56785190c923b0c7068cbf1bf21f346a28cf719c6317c34b8c710aaa272c20d833d10063334293862f17fe079c44980bf1daa3a0c211857104ba008a0cac483032914663c682dd0d3908fe5698561159e2b3428c889f1bf222ac5688ad50e1e2c1c11f88210dba30b44e68c348a332b4c2b080050f1a1a7c34e82df080a37e411f8ace880b184c4cc8acd10421c3c17188bd0a7108fe0028055159a1a6456581e719ee338c20d87cd067a200c6388ccd0a4e317c317889315a619247618e0d1c8e1a5c76a8e831a8a155472d840480c3058c11f806082e305c4036400f8a12003c42386370a3115c672d85b70c3e16043cb4519933222c431d4459959a28b43b387288887231c2c98b9e885701145d04407886a23043154035806a2b4a043c31f0a26021c1fd82d7880e17a20cace4519962b443368c73032a1efc4c042a393861832028c057062a1f7201aced50f4d001634c8035000a2b543dc8ace806b2b5c56a85d515a62b3c10c800515960d4c01a80510de6307c1aa82e1017e0a8c1e887ed0d461a82151c93915a9062e56b83530de608642ea84ff002e2532028c051001d00d60028acf15aa0b5c44f803482272b346718afa800b2b5c56a8acf02262b3c56b8ad50baa09bc0024113959a0ac434c8aca800b2b4456a8acf000a015456b82190182044c22885d50afe2b4c2848a4306aa2e4435a82a30a4614cc3878999074e0ea40c5895112aa0b9c5fe8aca8317180c319809f18fe27f2002cad515ae11445698a430e1e17540028804822710ac28c85cd031501e62c58b1500f21162025c1130096320a0bccd45159e1e740bc42e598e6098417243778216012a16bcad70baa142401a88470a7622ac1e883d31819012e01f83b30095075e43f85f319322d9422181d6855b0ab41bb40ad869a17a2002c055092a2b3c10c899915a2220c21885bb0b5e252457885c50ae2027c5488aa105c202b46528631170e1d6c31b87670ec619cc2f5800505ae20522b8cacb0c6a1a542e78692806b1ee45698a4315ae08642ea850908a20c7c2b885b3110600d23ebc63710e51b8e66686e28bf7142c0a38c8d1359008e15c82010bf6008c2e3406d967a01b23e8cbf1133905f6085810902f9))) (q (q (ReplayFast.packedGroup 6 0x41212dc99912fd091e2ef82468433166410c42478be6163c774821987221292023c04715a900ce0148032838f316448541058be601e643f84a4808f011c5658698808f01e432b8cdb008e071c14b865700f232f2023c6991cb6041400280550cae01e41318ad71d06011c7228df9046635bc67b8c710df223943fb8c9510aa1efc34b821903ca0a641238ec316ea26445c485cb0ba2071c1b08043133203046198ed3183a239c2eb84a510fe17cc77284d714c20db43d88a4506860d3c05842478cae32f403c42198cae01e41318ad708a216342bd41c78d32041400280550cae01e456682631d0637e41198d6f19ee338c20d87cd067a200c3fb8c9510aa1efc1da80471c8a31c40bc84450532068c6398c8f17121e0c65e808d1cb6398a0d1cc7119ee35bc0bc81a2820b041401a41a9919e239c2eb81a910fe17cc3078ee5038e26da082c25b048e2b5c0028055008e391432b82331bf233dc3df869918e223947418c5f14aa0a4414b800500aa33dc6fc8233008e3914123825b0cae1efc56b84510d3231c447282191d06317c52a82910df21c8c7068d6f020a03cc3c98c9513961fd414c829d04d90a5e021845105860a5c630429d98e638841b18c60852331c437c87231c1a35bc56680e7020a03cc3c98243192a1fd414c826d991e2e247618b751cb6398c0464219852209b4021899904320964058894505860a5a10cc24715ae0a44136825b07960d3c1b68218852f1ec449e42919bf200141198d6f00aa33dc32b824715ae114434c8c710df21c8c0828c9510aa1efc0238e451cb633bc7068bff018209b4472825b1d86317c52a80f3084e272c4c88543052217442e58e83171202341428e6285232b5c228858d0af50a166398e2107920cb46308a6106dd09b6002805519ee195c123869918e21be4472872304b638340238e45046637e46b78acd19c604146668179192a1e4c4e58bff0fea19b434c8c711ade2b340bc8cf70df21c8c0828c950fea1efc7618e5b1322150c74180e71712090c731808c84b7195c03c8cbc848f01e432b878d14fa2d7203cc07915a903fe002805519ee2b2c34b8c711ade03fc3bc856d03e901e65698079186508d663888e51d061efc67b8d6f159a07940bc874d034631ca0f2cd6f0df21fdc64a844501e6317c55941a381ce2ce203cc6570f7e2b4c03c852d1daa011c72284490d322b2c193843f1142396c01881a30f6224d20d1cdf9000a08cc6b7805503a233dc0e78c9510aa33bc638817901ce111459c86ad1322398c4278e830ebd01e656a807918662b4a0a7c991171230740f2888d1cc6175c63984a50ede096c43f8a0f0be501e602a8cf70cae011c03c814f034606fc672877d1d86074472287bf1cb637e400282331ade015467b81cf192a21547068bff084e0a6456986491daa26442a188890ba6129442085f3183a3a0c5c442198f6203420dfc7bf000a015462f81d119ee1c943fb8df90466383434c8a550f2635bc64a8bff1c8a1f346a28c69057a03cc4e5866d15a619247618ed51cb626442a188890ba6129442085f3183a3a0c5c441a395a600c427a414f8cae053c0c6c78d0bc60a8c1e5414f95a600c427a40b38ac62f3a03cc00500aa33dc39281d10cae38340238e45046637e46b78acd19c61f3434c87f70756068c0738c950f2621144e587f50d0e19b403c808715a600c427a408795a619247618ed50f7e323c2a188890ba6129442085f3183a213c72d8e6280f3195c0028acd008e1a74146878d0e1e1e4434f804d8f1a0bdc56686dd119a20f4410870f14fa11fc4cc84c7090a2a94398865f0e5a28b451885bd0c4e12742f5886b05220d243b882ac808f2b540238479009a2b2c34c404d8cae01341318ad706a6011c1aa842300f22d5423384690de62c0401c803309ca08d41c040798cae01341318079041202cc56b8881008e0d4c1aa8423010e195c65e804c810f016c18f83710a7608841d785cb05b622b203cc005159a011c32b804d04c62b5c1a98355105a20fc1108cbd00b7108c2848078809b013456b894315a501360238479008e2b340b88218808f2b540a7808715ae0134023865706a6144c21180c1197a016c03c831f08a2162c16b414f95961a62043c04d0cae1e3453e8b5c809b2b540268acb0d3101365698087008e195c5698ad706a606fc22e85ad084606341ac835b0bd213ac278890b02b6053c0268b230b8e0fec115418d95ae195c5698353037e174422e85ad0b0e010c211839314ae189418983f707e20fe449a83d90436242c5808b2f01b22a0404082c1021e12040aa84b9031a2e7c2b485c88457030454041bf95ae11742bd81bf07ee17a41c94087808e144c21186570892021c32b878d04da1a64565822b0f1a195c2248a7d1526011c1a9824684db141415183ca810f248c46e80870d322b2c0608adb110e0202123c0310a26079c1ac835b121624d42be84c909f508ae32b878d008e1a6434f809115961a7416e86890b2a00c40d781b503ce19642f4404795aa091c7068df9000a35bc02a8acd19ee338c20d8bad039e32545ff823310aa195c34c8acb18e21a5c0bc89cb04c62b5c0238657048e176c48783ca808f3b0c284858b08a2211c60983971d0602dc1428ed31cb61efc4cc877b18be039c5ba842d052e2b5c70684231bf2146c6278091008e) (ReplayFast.packedGroup 6 0x2ffc0408e45009a317c52a84271a8a2b2c34b8419067e272c3368b7515aa17442e585670182041c647826d011a396c731410788a20a12082ce5b036a0a5c7618047009a3a0c0408e451bf200141198d6f00aa33dc63888e5039e325442a80350f7e38345ff810519ca3334213829916ea01bc56586971d0635bc7068cf711ca073c64a8bff199a109c3df899117122b542288a431a8a2b3c62f8419067e272c10a8e6316ca233c0d488e71222041c2eb88ab02561d2c252825b126a21fc4c580690be625cc26f41b580de004a082c0350f7e396c62f82971d86013474180811c8a37e400282331ade015467b8c7111ca073c64a885519de2dd4037803504c638345ff8acb14aa03cc21389cb13222e240ef8ad508a219240da8e831cc609b408241df9da6307447385d7094a21fc2f9860f1dca3b9c0ef89b6853f0ee4348429780de00d465e426d909e396c731406f8d3201bc01a87bf009a02047228e0d18be2b4c3248ed51d86011c7418df9000a08cc6b7805519ee31c447281cf192a21545678e5b19de2dd44448bff15961a5c2d68ad508ba144c6a28a550832109c19f899113962e2460e85f30b32129443f83910aa215bc77486b3136e2d94731821518e633945f6828d107e0c8a037c69900dd085663982d50d5906d656785ad18e6388471183c50792081c5e7875d0af2026c19182ed0a8105ae5b2829680df2b2c060800500de38346fc8d6f00aa33dc63888e5039e32545ff823310aa1a5c01a87bf159e2b4c2d68ed5009a02047228d451d06317c52a87ab067e109c4e582991cb6053c6398e211c460b0c0598bcb0eb901be5678ad30b5a2b5422e804d006a011c002856700ae15442b7847f0a3a01bc3c68ad5051a1a7c34e83cb107e0bdc552834f0b7e05aa037c69f036a0b2c03780471156096c1e580c113160d3c38080690bd101be246874300460d34037806b00d225b42958aa5076e0c6c0af856904cd06d63c68ad50d3a0f2c17b871b154a0d3c40b815f107e2efc0b5c5e90919013602a804d14860ee40b586350b9e1aba0b5c0351bf200141198d6f00aa33dc671841b159a1f3419e81cf192a21547068bff0102391463881790fea272c33681b51d863a0c5ba804d0f7e098c07386ad191e2e240b58df91d86192445285d7094a21fc2f988cf1cb6097a0b5ced3183a22342eb84a510fe17cc3078ee51dce26dc50d84e116ca29dc0b541b5806a32f4026c0350f7e2b4c0268ed51c1a37e40028d6f00aa33dc671841b159a1f3419e81cf192a2ffc11988550102391434c8c7102f2272c3fa866d1c1a272c3248ec31c8a039c3568c8f0a8622247418b89183a17cc2cc84a507223ba44db8e5b04bd04e6444884f04d901360408e451bf200141198d6f00aa33dc671841b159a1f3419e81cf192a215401a87bf0d3231c40bc87f5053238344e580e71d063b540268e5b03ad0136566870f0f1a0a3434f87910d3a0132040c035008e2b541f283d307a202042848b7b11aa0d0a040c035197a011c1e883d3006a0f945678ad515a608540218513126a0e4c5bd85e91216056c230865915a616b456a845d07a20fa41e983e10d320a7c565813901822b6c04081b50d1102066568b230101085656a8acf15a616b422e8035008e0f441f483d307ca1a645658215000a2b34387804707ca1a7c146847f0d3a0f2c552834f0e620d0c32f850d16f5085610a850915a908565bd82150686242c0ad83ed0cee13ac56d8b230d8908560238acf15a616b41e883d315aa2dec3d483431216056c1f686770b96174405441d78d5a053a01ac04715a20f441e98ad5006a142418f884711aa0d0a09ccad5180e12341ad890a80f737e435683871cc62e243c188890bae075c252403580f62b4447e803480f737e400282331ade015467b804715a21a6463888e5039e325442a89990272176c44788830d7a0ee4521866f159e396c74183d108460f4c7238e0d15aa2b3467181790e1e20845538ccd0fea272c22d82a104121e2c5fd82151836219442e88010556190c40a80e708620cc436686ad0d522a440a78ed313f61174603875b0c9628c42848c3516f60dfc03d834309e2284a150cacd0e1e220c1dc8a430bb6266441687910d3a1c4410a8ae7124e190c3a387370662197c5168a3113ae0d0450341398d3204e456888fd159504e66fc8005046635bc02a8cf7008e2b4434c8c7111ca073c64a88551daa266472d8e830846391c7068ad5159a338c0bc870f10422a9c66687f51396116c09c878d0f121e2c60d83cb01ce21ec3568643029e39bc7388b4f07b6257c4b289f3133e14241d041399bf200141198d6f00aa33dc0238ad10d3231c447281cf192a21547238e5b19c6333422d8e0d02f2272c3fa8ad515a6117476a8e83168e0f4421183d301ce1ab409c8005159a1c3c34e882d107e1a7c0238ad115a626645a383d108460f4c56a8091119a142418f884707fa0d0c1a786fd02ca0f2c04f885d0d0a27944b287ba8273053c7378e71169e142418f884707ba1dcc1a18adb068e031409c8490853f1a64565899907a20f4c56a85670ade123445585e900b20d3c23083cb119621ec1908b050c85011e0238ace853b2b542348706820b2d94082414f991e2e243c1814f0e6a1d32082c8cf02090a5e3c18c99020b19740824291911209b660e81058bae)) (q (ReplayFast.packedGroup 6 0x27fa023c60700f100d60348ad50a120d5426d8081006a2b5c0028087189a2b3c5d18457174e16cc59e811b15a619246a28ed500aa1efc72d878d046637e467b8d6f0d32317c74181d10f56073c64a8855014600d4040804715ae01a40438acf15aa31341aa804b02e22b32051ce4519de0cfc222899117121cec44485d3094a21042f98c1d0d3e3b0c16e869c810f2b5c3c6843f12e22b4a040c06915a211e45668081159e00d456b8ad500e605c2040c069006a10fc569807395ae1e3434f869d0d7101a60408ec300e601a456887bf1c8a383472d803515ae00143c682331bf2015467b8d6f12e22b4c76a81bf03a2192467281cf0efa325442a8bff19de109c4c885431112174c25288410be630747418b88810301cc0348ad1006a2b5c0c6406980862b542848047006a2b5c3c68423063e211c46e8c2911561a6456587d31332020402c80c103f62b4c35b875d0c86221443d83cb069e17a42dc8069059a0b045408adb159e06040628443014501ce03987bf01ea001402a8cf719c6106c56687cd067a396c1198df91ade2b3c0e78c9510aa03e47228cef1c8a001402a8cf719c6106c56687cd067a00d456b8df91ade098c34c80e718be0eac1b580f3057a090c04340f980e603d4023803515aa0f9c1f483df0d322b2c18f8ad70a121e3413187d315a6123c56d8b53018901ce34c8df9000a08cc6b7805519ee338c20d8acd0f9a0cf40e78c9510aa2b4472380f51d86396c01a8c7102f23334222845b1bf238344e58e471cb62b5c3c680e70d3e090c34e83871cc61ae42a18ad31daa192403988890ede3a0c3d240f5806a016a040c03515ae29ec3c685e3099a270c1e5405b8d3e1c7c34e4035806a1a62025c3e5072500d60828ec3006a2b5402d851306aa136c0238acf159602042e585d116aa159407a8e4515a23a0c2b38df9000a08cc6b7805519ee31c447281cf192a215434b80431a8a396c3df8cef16ea03e40238ad5006a2b3c02d8acb0102172c2e88b550aca03d47228e5b020a2b443df85671d863a0c6fc8005046635bc02a8cf718e223940e78c9510aa33bc5ba869703ca26445c4806f0a260d5426d85490182012c56a83610a260d5435983010b8e06b40d782eb0c0a0edc0348c8880973b4c60e88e70bae129443f85f31dca3b9c26b8a6109c2137416187c916d210841a381f7009503e667280f918be03fa07ccce50f7e11144c88b89011a398c3438c5f01f214fa082c04715aa00d4567805b159602042e585d116aa159407a8ad1197a041207cc00500aa33dc6b780f8820b078401a8ad500b6144c1aa84db008e2b3c56580810b9617445aa856501ea39145688e830aa6159c6fc8005046635bc02a8cf718e223940e78c9510aa1a5c6a28ad31daa28dc29683011cb61efc6778c5f0f560cfc222874d0d0e04142e38acf035606bc0608377076e022c036410599ca03e63cc8d090ef207d40d381a5082903d61b0851300860d541e9842307a20e4c2d18625126a0f8c1ed83af07622dbc09a8174810300d45678ad506aa244402d8acb06c2011c14e85a315a21b9c07c8ad304c60202053c44502090206299852308a22b2c1b0851300860d541cf83950102048c49682db121615fc56f40818a260ea41d3839f01ea048c035893480b71a6402d407588a2142442380a680b702047618e5b1bf200141198d6f00aa33dc671841b159a1f3419e81cf192a215401a83b515aa011c5658c7102f2211409685670a92172c2e885650aa63a0c02d87bf0256068c2b58e450b6e31cc5ba810680b711441aa8ad107a6108c05b805b06e209f403a412d808e00d4565800500aa35bc638817915aa020401984510a123b0c72d8df9046633dc671841b159a1f3419e81cf192a21541aa83b5087e02b44888ad3014e2b4472287bf04c6111467789910a863a0c5c481a916ca398c0d18c72820f2644731826d0119029e1cb80a70b45020634c8ad503c2020472d8df9000a08cc6b7805519ee338c20d8acd0f9a0cf40e78c9510aa00d41da8047159631c434b8179108a041c2e585d10aca154c09687bf0ad604ac7228235197a3b52096c047020e3a0c2a9856515aa17442e58549000a015467b8ce318e233346b78179006a2b2c228850903c2020472d8df90466106c56687cd067a073c64a885510421c3c1aa8ad11c8e108c18f884706e2111422d839b1022168c1d78a7f0eca08f40f7874d1da614b445080a709220f1c062412b8a122b3c1aa83e107ca0fa41ef884706e21f542d183af16de14540a6828104f619da083c0051ade015467b8ce308362b343e6833d039e32546fc8c7102f2211401a8ad503c22b3c0408e5b046621541aa83b5087e02b44888ed30a62041c3df856b02562a2456986bd008e11442848acd0dba2084387835507c20f941f383d1108e23d458388111216029c61a86d914fe116460f8491140a27944e687650ec60bfc2a586690bd504ae722844501ce264459c86ad1cc609b43c188890bae129443f85f319323a0c5b2410795aa142401a8ad1063e0e7a082c9cb132231cc5c48e6302d5020601a80470ace10fc3378ad280df2b4c76a8649052101365668ad507ca0f4c1e8812c806b01540378a43006a18d411185cf053d00d601a87bf052e3b0c02381051d0637e400282331ade015467b8c7111ca073c64a88551c1a) (ReplayFast.packedGroup 6 0x81c01a815518122b3426a85e90a260b0c22e803104ee09c413a802b00ae054c1a189350a56148456f803a805709d41388277058616b4103845d0a1e00c42be82370056108420b411d8412081c595820515ae19045698ac9085e14bc0fb82e90d3a1a7c46682dd19ea2b442d08c2f0846013c3a28ba50eda04720fbcacb0d3107ce20e894b0b4228f20f7c25d0ede2c620f2c47f0c7907864ab85ae83bf2b5c2fc878683b32e9459141cf959a0d1c2e38351085629120e3c63d15ad033e10180ce8217042c3474129959a1f3467b8ce30d322b2c6388c5f0d2e04a20e0c783193206fe44680f880bb2b4472287bf00b905ee19b894a82c7058c2f6817a812b1b141618c03012906d61048bce8367144416241b18032007c0108094835f142c0a38c87135906b610f820b03fa07cc02181c083572b2c638869700ed06a656885a31801061e5648ad50f9a2b340c382b70f6d069e5668085069a010c0d385d5134e306c569822315960ac456741a7831a262c2ee41a384022b3a0bdc5090bdd03665648ad510c2068c06c8acf09fe20145d58acf06b2119c4cc82b9041e02fc2ea81a708ce2b3c1708ad113322eac387820f0baa25542d781a913322b4456789550b5e0d6423382b9041e02fc2ea817902f609ba0d4cad3148618cc17788830d7a2bc42bc82d1152216843ed89830eb5069e0d38ad113321c3c2ea8a43086212542838968834f2b4c0bc85ad04de05ee02b817b061e27e40af85c70cee069611b83b682f7015c223888f061e10942e3817a81b30364002820f0572330c048859110c22b542118039007e1bcc56784ff0d8a0f4418987dd02c2102206cc09110c202fc15c842301b1068e56a8861159a0ac456741a185720e120c6c99912fd061622b845d176630ea0c0c91913e60d243758916825b11cc096417d816a05142444179959e16b45e741758a6219e20b8c9510b7624ec49f82b3094d05ae56b87a10f8901be0378cae82d3332c4548c250ca505363fb84ce80ab0154564413d874a33dc3e686e2827332547068bff057a332c5a48472826b0d2c06c412d848a22da095cd2f0e460fbc47287f719ee2b3467187cd199a186a090c70f0e3a0612089cbcb0059041e4468c4f061603e2082c58d150902d605a8c9081ff0cb40b48b3481f3177c307874f0431003e0d081d9001d03d622888d0808f307402340df905e222464c8837048d037656682c3008624f2065c5f30cc6183a051cc4f04c2103a04bcb0117e101a648f83ca807b2b3c56a803d15961a6201ec03d15a232fc01a40419332227c1e5887b12fe22f4321403d933200d401e871900d2028c04b870f0d3a1aac1618040812f00f401a8719012e037c1e54097814601a401e869913322b4c29685ad06a60d8437987190e3a00d4060869d07961aac0e380010ce2056c2308659143a2c8c4ce87d10fbe06cc1cc809680d300f401a8719113e26644bf83cb10f622f4321405985e20f2a020c50b0b160d4c1b086f3079601640008671126a170409e80ca807b00f40518361006a1a7434f806901ba32fc0204069814600f41b0865515a500f6002803501ea227c4cc88830c860ee405180690d3a0374228850b01f2028c01a80f50772227c34e80dd0a16162c228801301822664441864311ee186431b88db136a248c0be810101fe082451d899d0fa22e4c01e86cb07c606c424340ff800a00d407a889f1332028c1dc869d01ba26d4228892300d2030440b82cb0fa103e607c8789117a223a07cc0c1113e2664441864311e21af440b87910596208c0908bf11522290c02c8309156e094a07ac035113e028c0608999084625fc45e864310f60f2c1a780f50b4600dc36040f592862b4a06ec5db1641028e03480a315a2001456680350e1e208440b87890f161aac4c3825a819331dc03640a3800a2b3438780691042205c3c48035159a20844cc888f154e101a034c06915a232fc01a407d854a309466540798a8604e2034ce5b006a32fc034406d876a16da034ce4700da01a403c83610083142c2c5845108460d5418f8397182601041eb85a300f901a603c806d06a601a47418ec3000a015441d8c710e4635bc472858919ee073c64a817910a600d44fb801301ce028c769852d08a200cc2848b7f08c62d9c45040a38bb200d43d7889f1486266444185450b0a23b45ba86a913222e2460e88e70bae129443f85f309be14241aa831f032d021e1da856a80f301e403440818ba214cc25e40798bb600d406f83ca80df33dc089406d806a01a4441889f1332190c45e897e80d300d40348cbf15a101a61a980690102396c51b8ec315a6001402a803500de20ec0188ad30a5a11742d6883f0182088403687df07460e744a08a1d0d1a21d40ad802908de0372037c06f06c2021c03c83d10aca297c2d1406f9d0635bc67b883b18e223940e78c950e4616244fb817901ce246c06488530bb215ac5ba806f171226446658cbf1c8d021e1a9836115a611742d68c070436087448585a30656107c188857b17d20fd41f985c70455020601a8ad300d232fc568808106c21952040c035133210d42654079947625ec226890a808f17dc4db804680d300d465f8ad1006a01e44cc889f12fe0d4c56980c100d2227c202407995a2250c569406987a2227c4cc845d117a190c43d83cb069e17a42d184bf0fae)))) (q (q (q (ReplayFast.packedGroup 6 0x866420800910fd01e60048078812b025456b405180a22b5a0f2c1e515ad011e0048046829f00240a741d78012075a02cc05915ad029e00480a680f7002403d418b8012062a105c47515ad080e004874c83f700242eb408d801202320f3c00904dd03be0778ad683c7278456b41cf8012226a0e0c009186506fe00483d8836f156c56b41a58012182a0c9c0090649060e2558ad6815f02bc56b41758f6a2b5a0b1c9ab15ad056e6178ad682ab00240f14153801225320a1c009172904f63868ad6826b002430b412f801215e2084c9c515ad041e54b8ad681f31e8456b40f594e62b5a071c9c315ad037e004857481b7271c56b40cf8f3e2b5a03cc0f515ad017656887bf1c8a383456b8acb18e2333417c824304da398c45280790bae3b4c252817910fe29dc2f98c4f00ba233a05fc41b07de0a1a05acc7300bd02ce3f9895d050e07441f780551a5d02ae49a8a28812b202c0fd800980122b5203ace630f7e2d92031c3430106128a02fce5b0f7e31b202bcb0101c500ee03f8c2b0685004e566818300750026567800915a6004a028c83d0bf9013610383b3075a025201ec0550b1a081c2288ac90586142c07f8147051225ba01dcac9159a0b0c2fd4037862a1ea2018cce319ee317c2574009801200c421f402b807a2b22013c0850dee2ba2011ce451c1a097c64c81068013009c004869f114e18f40118031040622ac44f8df919ee2b2401e8d2f08e21a941038e831c1a1a5c0c98d6f0d3231c43fb8c9500563834004889f1bf21a7c453863d0046064c6b78203159200f46978cf708e21174018869918e21fdc64a8bff099e1a5c45586a5040e3a0c3df866718be3b5455981db139600dc4a1804b07be013472d8ce316a61f3429e8d4502f210b40888bed0cfe02ac0a185170daa20d42af81c0806f080c67b8ac9007a34bc23880090d3e229c31e8023032635bc44f869918e21fdc26787bf1bf2383462f86971566076c4e58c9517fe39143fa85350cce3b543528e83161e1a74132803b14ee35146398501191e30545c48c4f0f0620cc5b28c99111a03e441b8e5b105d00ae5688e4712860f4c0f38e5b159a338c09e8c5f01ce1fd42948243070e2e243c18d4502f2017c1ea8025042e06fc76a8012804f2b2c34c4025905e20dc368876f0cb5008e018845d1156227c0118601159200f428782070b5a16344d8891100a22a8c2958075005207f456880cf017e0d0c0a98085013a2f44127400993322b2401e869912fe2b2c21280c100c620fc17080b50d322b2c03182ed05b60b8441f8013018226644bf84250d3a1a7c564803d040e16b422e88cd0056266434e869f119a1a64565806305c220fc060897f159200f422e8031197e276c02c898d130a2b441a7879f0e3216444b084c7102e0b2c57a813511ae052401b8027004a11641c78175152e0022015c02b0a1e042c0598ac90a1e004c06082070b5a11741a7879f0e32205c1658057021e120425c852117ae19da02bca4502aa0edc01c857d010a015c1a140b38dda0f2c3f2832110c6163456880910a9a0ff4566870f01b60b2c33b80b3039e09dc591840b173d036e048850f040e16b422e8cc30b2e0edc36282a7164502d622e82070b1a2b2408581630a122af40fb82cb05862bfc35d80cf06a204245668a45170a1c3c0db8961102e1d943b08ad114b625a2031c99912fe109434c8acb159202d403185310a56148406d8acd0e1e037c0208435118222c43cf867d0da61ccc22040df95921a6456580b500c6143c06082070b5a00ac09781550bce080c564803d0a1e1a646388acb133225fc21280b500c614ac29080db0256383469781290fde37e44e58cf70d2e338c62f8acd0f9a193c06c8d6f0f46039c060869f0d3a004c015812f148a00e408585ad040e0cec268800b08e21fdc27188cd1daa3a0c2be805706860d3c0e486ed0796196c5f688630a6e313c72386e10a2e0f5472d861f0f06037a0aac67704620692097c5210a562b2410385ad021e2f5c13540db818200f4085820709aa0b0c02189090bba036c2f489db09de295c04a40b595921a6456580c1133225fc21282070b5a042c0fb832280c7004c060899912fe109434c8acb1592081c2d6845d00c6266434e869f119a004c060897f084a1a64565803d040e32fc4ed805915a21e7c38c8591016a057c17e867d029232e456640b5867612c425c8b23025e221405a85c7159a190c37d86d315ed018e085802b16461b14135402b818226644bf84250d322b2c34e869f1592057c031847f03ca0f2c38d867d159a00ac021890880c7056c0aa8ad10b2202444b08039170a018c08483bf1449080e564845d006212dc02a85ad040e16344cc815d0a5e019c34c897f15961094060801305d22c8c2e38a45067600fc1dd415395961a6205fc1530a5600c422e80bf11562b2400282b9113e008c287820f0b1a2a8c0288a8b010a1f0456781fd8efe07e20c9c031134e2b3410780d9069a306c56782e117ba179a0a9c031017e22ac48840bf817e036423f8ac903261a64565820f02a60f2c2f38bdd034d02fe34c8acb159202fc15c845d0b1a096c212816283ef117428487c2832700c40c9843882c72f2c0b1405188ba00c41ac805700a22444254857c82a72b3c1708acb0d31006e00f801b062a00b201dc2dd040e05e2015cacd0586) (ReplayFast.packedGroup 6 0x2dd4017831b0dca0d1c0018065046e34bc39183ef0fee38342ea8d6f192a2ffc6658991171202347318c731396076c01e82c680cb05543e58507122216bc36689690a62254440a81410eed00be11b858d040e11440be8ac908421424287848f0f5205b40c886e5068e00bc0328171110626642d985ad0b5e1b3407880e702a105c60aa85d100d62f5c629897682d3306c3e7818d131603fa0a0c83f08c903fe72d82370b1a081c228817d17da38345648df90c7e215c4cc87bf018214247418d2f0216320c1a387c3063603fc769806b0e82055402a88ab0b5e04ac094897f0d621dec0534135809e1bcc02a40ed840e143c174845513d62a52073cad500d610ea06ccacb0d31033656780d90baa2b2406681a708a2079c387807995a6290c09a85b313320a0c44187ed12961b3417981c517620c244a981710b6a18b448188310bd6223a02acac908aa08dc1038999059e37e40668d6f1a5e1bbc03c810507a6338c0ee8e45192a12b41198054819b17540d040c982fe093a05ec88511062f62059ce5b132102c667b80e6810f317c6718ac91ade08dc6978bdf031e1a6203dcac9058600440c480bd11a60dd2035cac900f6021c5aa80b11332081c34e806b0e2a02cc44f869d0e2a08dc0d48ad1084602444cc835f063e243434c897f07962b2c369803b05960b8a059c89f15a2164460b87590cae052409f85a312fe030401c86c305c502c60d48ad10846142418f8847121a0d0c1a783ca80f708dc0438ad11332396c2c88e471a8a2b4c10386a50baa35bc7418d2f1c1a096412b824101621a640608acb18e22b2462f86970e4601dc05983ef029a08cc64a87ef0fea08d403d87af16423b0c5e4835f16ea338c3d98c15048608fc7318b890216196c046407b810e08dc69785d515a21a64638872307de35bc62f8ac915961a5c03b814d1c8e02cc64a82330fea08d40008e5b1a8a3b4c56986a516aa3a0c7068df9019a15344e586bf19c619ac03d40878baa32fc6fc8e0d1ade08dc0598c9517fe34bc3528d451092138c56489990f7e172c2e88e8304a6050472284231cb6153467184ad0466021c7068cbf1bf208dc697854d19c612b411989cb016632545ff8d4501da08dc65f8df91c1a02cc64a8bff1a8a34bc2568233019205a42ff83ab0d3103b6076828e810f021c4c88b89046e396c2c88ac9012237e470685d51ade317c0598c9517fe1efc6a2820716aa34bc1af8bc90a12211c67184ad046606b422a85a301be078403841ad9c1a272c6718ed315a608dc35285d51ade172c2e88d2f19ee03b452187cd0e1e0a3c60a822b0a36313c42f866114ed050613082531592010c0db81410b96174411b851302fe0b0c2c68147035a0942130cce3046e34bc3528d451092175462f80b31ade325427184ad04661fd465f8df91c1a2ffc4e5866d15921efc74186990baa35bc11b80b3192a34bc25682330fea35147698ad30b9617445658c710d2e1ecc72d827f13220982066c50915760d4c42380cc84c32e24115424f8a262b2402184f9115617a4060818d131624220a7c14f18e609743b7813a836f175465f8df91c1a35bc11b8c5f016632545ff8d2f0d4a351442484e30fe62b243df8ed315a63a0c67b8bad148608cc4e587f50cda396c4c88b890456093c1728261036e2952129c5d5197e37e47068d6f046e02cc64a8bff1a5e1a946a2884909c62b243df8ed315a63a0c5668ce504a60b0c11989cb04c619b41328e4504da06e4564426d99ee1df417287951712396c1154265959a1532131c207115216dc722825d0ede1c12129cce50959086e5c48c731112086a127c9cb18e6398c5b2873b1932029c44687350c3a07ea125cb890e76086211bc0350f9e030411b42478ad616143df8610847f383431c8c770c3d08f65c48218846f08dc01a889f080908667618ad31daa192410c4237945e2b4211ace471cb615ca119cacf1a8a092a0e7c97517be32bc6b7818718f906de33282e68277081c17a405780ae2b2a08ccacd058604ec54e406b95a22b342a64055959e08cc02a8e831cb61efc564863f10aa1dec56781cf036e081c28789991c1a220c2c6850703ce1bbc09a8af10d9a3b4c042806b0b56255c08c80a7078a0f245f0423383ce2b4a08cc4d7033a2f8413a811883bb01546978ce308360fbc3fb40dd959a037459a41c58dd628444c98a06828305042108ac88283144c5aa85dd15920b0c042809101162b443e78141077a03fc3de837d0bd21a74190834f042224bc34f8165124e2b4a0a0c51302fe077458481c50bd205043e38380846309c416c421991121ce40fd41698b6e05a44e58e47000e38320d4c011002e06a2039c02b00e5016e015805a83f708640fd85d280c72c040314215842a2b3a115c73b001208fa0b8c2d302e1088625f8ad482070154081421f8fd62b2210ec90515a905f60be8ac88217042c564403380662b22043c0870a7906ce2e581b281030bb404041f381b6204a0e4c1090f010016002828d15ad06de1038009161906660cc82428193032431c419b8336090a0bdc005187905464a8896a826f220c2fa869f041605440ef88a702f504ce02a8137026607242d081b6825b2b4418c81f2816b34bc0964047816a011a0edccf71566076a10cc2190949086e02f804680a7014c46c4005800a2b2201ac0351591)) (q (ReplayFast.packedGroup 6 0x2e240418445058e1a64638403795922b54284802306b20c540d48451091600dc0c88028806f174415f82c915be00dc52c80d2806f32140118ac915aa142418a81a906b200a465f837f15922b542e882c9057e292c5b883d11c8a06a462f83730d3204da014ccbf0f51008e5648ad508a216342848aff057e0b240148699159200ac0308ed315aa11442c6817d1596011c2e3802280532b4432b842315760c7c60983d3027e0ff41a185e9038600a401c838902ee064457085d1015900ce5698ad508a2163409786650b662b3c578805512a2290c173402398be2b24565869700560b0c15c8d6f18e20b1c67183ab1da62b540198099009e040c56482b9197e37e47618e831cb61efc6b7802b1a5e0b0c671841b07de1fdc64a836910a61dec5ba8e0d0fde2b54284845115fe18e40418b89004600dc12f80ca81332b2415c8ed3006632fc6fc8ec31d06396c3df8c5f15961a5c01582c31ade31c41638d2f19c6106c1f787f7192a0da4429877b16ea38343f78ad50a12114457f80b10c72020c5c4802301323914423803681332b2415c802b058635bc1638e830336017c06540239d061dbc58d802280672b2415c8d6f005634bc1618ce308360fbc62f87f7192a0da4565869718e20b1c4298ad50a1211445668ec31d06001c1aa83b5006602c42ec807716ea0264722807d01062e2465f8df90d0e017c065409995920c7c0cb8036808f2b2415c8d6f005634bc1618ce308360fbc62f87f7192a0da4565869718e20b1c4298ad5008e0d5465f8110808f2b5428484510636122c0b68ac9008e32fc3d440479c1a1fbc56a850900420074641825d08a22b247618e8306b600dc72280770fea32fc5ba80831bf2222402340618d322b240158ad508a216340be8509013201842608bf50236304c7228ad114122b2c2e3815106de388204cc5d10b520692030c15501322b242108ad50a12114457f858d15a2195c55d831f07a604fc1fe84b50bd205dc030409995920554210802b15aa11442c6817d0a122bfc04c8e4512f22aec08f813f170a2c6c2d181f7081a325a04ccac905920afc5b8815502ce045c04c8ac9024a1a640a8409995922b5428488d5057e0b245b8815502ce045c2108aff148a2e1401f834303ee2d3c56482b91ade00ac69782c319c6106c1f784ad0fee325472d836915aa163407b822f1d863a0c65f8df910aa33bc5ba802b1a5e3a0c56782330b5a026422282670106128411e4167959204940158ad508a216340be850914122fd408f869902a1055656482bf05922dc44bb8ad50a1228242288bf518262b44722802b15922b54228858d02fa1a6456585c70236054656482b91ade00ac69782c319c6106c1f78c710fee32541b48ad5159a3b0c7418c5f052a0b1c6fc8853088a00f45ba8137000e02c4343805f010605065c480ca826f3b0c7418ac9057235bc0158d2f0586338c20d83ef18e21fdc64a8369058e214c6fc8445007a2dd470689cb18e61e545c4805f019504866778c95014d011e4e58b89008d044628484da81ff03c434e820a81e317d44cc816b026d039e090870f1719032e76188cf11ce032c0fd40df95920214012825a819b081c56740a98b222b0a046c2070361020e3df8cb280ef396c1234065828e0b0c5e083ea80bb0b0c4f189e5148e26ca01ec7bf053100de18f84230122164446a85a3010623ec038402f81822912012c4250f5900660dc8ac880131a643e78df91c1a2b5400480cd1ade08dc6978c710e460fbc06c8ac90d2e317c03b87f7192a2ffc0a6888313321efc34e890f0e2a1afc3528e831cb600646a2823313961dec01285b30b5a1b3466f8ed300d62f6c05385b71c8a080c47e83530a2e338c09a844e804b31c456a8009019a35bc06c8c5f121e1a7438a87cf1bf2006435f802f004a00f2017c7bf046e34bc39183ef15921a5c03b814d0fee325472d82330ef638344e58d4517fe081c3528e83005e33dc36f87cd182a18e44c88b890e7600f45e78bed189e18a402f858d0cba299c0fd81470d3617ca012c7cf15aa2b2428780d90a1205542e880a9004a013c0ac80eb0bca17a401b402595aa2b2428780a911061f3c34e890f0e2a01744878065019a35bc11b8d2f19ee11c4487834d03a21fdc64a814d0f9a084c56486bf1d06383434b8e5b0f7e1f3c1dc8df9068a317c5ff822314aa2b3c6a2823318e20be4352835313961dec31c825f016639140eb8b891da61cec2d68bcf0cba07ec2f98105042e338c088802480cb2b2c111869280bb290c6538345069e1bc41c585e903fa191c4008a50807b01ac0aa402f840e19dc5648b5b02ba02740358134803326641038ac9003200841a8827501362d4c4ab8af10b5e2a4455086c716b6099c41f815f102a290c1348167087a0a6c4c187e71192096a004c2371a5e31c439183ef15aa2b2428782070d4a036434b8e831c1a3b0c228858d18be1fdc0178b4f04ea28d40bd809b16a6338c0438d6f192a05343f78e5b13321f3c44189570ef637e44a587090b5e2dd44e58d4516b6141c41f82ed01be1ecc67b806b07be0a3c52187cd0e1e19244c8843100120172017c0d90d3a2b54638816901b22b5438987cf046e1634103845102fa2fb47068ac91bf218fc42b888313321efc0608c5f0a123b0c63886971d06396c07f8423084a391412d8cef1156) (ReplayFast.packedGroup 6 0x2b3c0158697008237e469786a50a9e351203acacf00ea11740c98033128501d6769808680c3153c28d403380822b54284850f0846211c01985a280131efc0208df900ba2ce43e68697005634bc7418ed3159e351435280b30a9e2e243c186290046021a001c02b008223f4722805d1bf234bc67b847118e21fdc64a84450c7e215456887bf0532018403c8acf00063834352877900ce317c34b82f90012005c35f805d008237e44e58ce5005634bc67b84710fee325422287bf1d06396c0418b890f06351410a86df00ea305432e80a3010101e6030876f0056010447e8ad11c8a01746fc8d2f19ee11c43fb8c95088a18fc42a87bf05323a0c76a807900062b3a03cce0d139631cc1c38b890f06017c0434061959e2b5447e8ad10a26000c03c845d00560b0c2c6814700c204ea040c1fb105e08b42f9407995aa005c035845101ce01e2004c02b008223f4722805d1bf234bc67b84710fee3254222863f10aa2b443df82991d061a1c1c38b890f06000c741805f010e002476a407f8cda08d2038c783010d01be6978acf1a8a1a940e7405d80ba35bc34c802b1a5e2b2462f81ab0465019e4148ac880bb2b3c56a85d50d3231c4565802b15920ac402e40118112004202ecce3074a34bc5678d450d4a06844ba806e804f2b542898207166e1f2c27b813503a6009c2ac814a8083010400b805d159a1a7c5698999113e1c3c34e8b210de20e2c369897f0ff60b8a02eccbf15a21532020c041197e2b4447e80988083013402e80410b5a2b3a02ec699159501065668999113e005c3878ad508ba25fc45f805d113e266465f8ad115aa00ac2c881bf01822b244bf842507a60f4434e869f0802005c165836701c202a403f857706f21bfc1a183fd069e02940b080411642287202ec2e30da6274c0b2404d840e2b3a01ccacd0e1e0d745bc851f0b8e011406b402981020d54015850f002e16342288067043a166c0fe80fd14cd000e015820706be391472d8ad50a260d54015858d08a2041402680030a5a00a40e0400395aa2b2c0158d2f18e21c8c1f787f7056235bc64a8697166e005c103835f015a163403280930dd225444aa83cd016e01c44a780ab13d2277c54180e700ba0b0c60487bf06d200e46778cf706aa3a0c5698ed30d7a053c03180b913e60604001813b02220dec311872e817335bc0158ce50d4d00a61108123005102de6b7802b18be076a056c08106aa00ac4c58987116606cc11c8ac9075a0ec4026828b00860b0c2c184ef004a292c04582db03e20d1a055c3550a2602ac16180430a1e020400b80930116291c43683210faa1ea41c18ac10b3609ec1e140ab8056081c00b858304ee01345888093148e21b461840998d322b2a046c61f022a2642008c4ff0022062a043cc99111a1d4c0fd406380c62ce2038c44500c732fc6fc40618636130c2484057802224d4055864514161da431b8756806f383405340338ba200ac2c68211027e1aec0fc830309e22f1403540178056005c5668ad508a22b2408280dc802f005c568803715aa00cc0038009159d00ee1c38140806700dc00b8ad10d32011c564801715a200ec65f8df90c7e35bc0158d2f19ee11c43e68ad50f7e396c7228ec31d062b2c638869700661fdc64a8039088a33bc0418b751712032c02f868710520be2023c009159d00ee01b8ad51106266400b8ad10baa141c57886cd12a21c3c40a8804806f005c568803715a62b54003852f02b211744cc82cf1bf20394064802b1a5e1fcc1f78d6f1c1a2b443df8e5b1c8a3b0c74187f7029a32546778bff16ea08645c48991088a332c1498086806f396c00b8ad10f7e3a0c7618e4515aa00dc2ea802b1a5e33dc23887f3175a35bc1b487f7192a00e46778b7504322e244c88ac918be00ec00b87cf15a100ee6fc844501e61a6452a403990aa32fc6fc403795a6079c5674033802e2b44003802b1ade317c0ed401795aa114455d813f063e1424245858d016e2b242118091002e00cc008835b00720e2434c816d00ad00ce56a8451157604fc18f85090916163405b8ac90846024400b85a300e205bc019801500c60362019cac908462b542288abb027e168c019831f0b1a02dc28483430bd22b542288017005616345648cbf061a023456740339592195c5648699005600cc048801715960f441e9803a80672b2434c8acb0122005c108803300fe168a019c6571591005e00b856280473a0c02f401781822b5428484510b1a008c1ac8315006e04bc00b84931221005e56482b915aa008c1ac83150a12114401580370352011c65f8be7190a37e470687bf002e00440a98e450b1a04bc2d98e5b0c0a08bc0be82c319c6106c69783ef0f362b346b78aff1d863a0c5698ed3006602fc57887ed18be31c41d58c9509c625544ab809f095a0b1c09c8cef0172272c0418b7517da067410d404795922b54228858d004606a401b8509062a122c097819f06b20afc1648cbf0f5225f4488403795922b54284845100460c54245858d03520d6415f82c90ba200dc0df87dd033e12640238a4b197e1ea2023c06b159d00de564802b004606a43df83d11c8a396c15c8ad50ba216342848451062a122c0be8d2f0586338c20d83ef1ade0afc1648ec31d0600dc10684c109b21a0c769811b18be1fdc1b48c95197e37e442a8cef16ea22240fd85f3183a))) (q (q (ReplayFast.packedGroup 6 0x6612183871d06092a00bcac915a20b0c34c8acb01221a22009cacf15922b545688acd01661e1434c8147159616740488065046e0d84009806b005200ac1e5401395922b3416180910dea06bc3a2825504ea1b140098096800f3a0c1254003959e000c565869880072b24003801f15a6057456a852f00062b442118091009e0ba400482091332005c1e5800110f6006400e80d90b6607645df401f9592000c568842301220ba40038009006e082460d80df0d3e030c04d887d01261684190860907fa2bc40478413068e005e564800315a2024456d4003802e2b4c00380370186000c078401781822b2400b800715aa013c0048037003e001c0048ad5003a03241e5401f8032042c2128c1b03190066564815d05d2082458c84f3036a027406d8342802f001c00480010795001e5648ad5002e00b406086990d3e1a74565804f000e08143a28ba500322b2456a86991596013c01680070e8a0304048831315b6047419482250225006656880a70036142418a85c7003208a41db4019844a089c24340079592001c016815d0d322b2c1748ad50182005c224826b0eaa09dc36285c703da042c0248019084a04040c681d5096d003e72287f5007a008c1254007805a005c2d98a930b62169c2d080610dae115c2f6801f15922b5401686d70a1200842d9806108ae2a4c2d085b1000e005c0608699039a2b2c15f82c905d22d4c5a881730866003c21b8aa9067203ec19a401f868e07b400ccac9007e03044d78a4515be0afc0f58230800f00645648ad5000e2b4403a801f005a057406086990d3e1a740298acb05d202a4056845f0e8a1b22056cad50dae2a4c2d0821e80eb2b2456a800715a2024400b80c10d322b6c093402d95a6008605580a50795005e5648ad500422b54297815d003a02bc56486d71646005c22b8423015a2b42010cad3004202bc284831b01c2298c3c2816f09150086564842315a2038200bcac9164611ac22b80ad002e168403a83fd02de0584259401d8042007418d802c811b1a7c34e808c81d72b243a28703010a114c1a140e795920ae4060820103623152072ce47033631dc1c380d50dc201c2071c69f0119023e568808f1889038600180fe81bf000c2fa40958006025206ec00302c50146001805081b7000c09940d9800604b206bc00301b50166001805881a7000c0f240cf80061a02066c00303bd0326001847f15ad030e001820a817f000c20e40bd800610ba05cc003060d02de00180ee8167000c0f140af80061902056c00309cd02ae00181f28153000c35c40a780060b72052c0030391028e00186ce813f000c266409b80061e1a04cc00308062b5a049c003030500160018004811b000c057408980061c9a040c00302e901e600182dc80eb000c0ad406b800630b2030c0030f890176001813c80ab000c0618ad6809b000c276404b8006071a023c0030211011600186208083000c0834037800603e2019c00301e900ae00180e28053000c2f1402780062e3a00bc00309990026067800380062b2c34c400380062b545648017159a046428982c3008605fc00481bd039613dc5aa8a3e802f00dc0198e4515aa000c5648bab0052001c4cc8e0d0f7e35bc0208df90c7e396c02e8017005634bc7418acf040e0ba4013845d0fb205e462b815d0b5a338c04f809b03de02f420d894910ae0fbc4aa8cef050e0f3c64a80a7008e3b52013c003159e0ba40158207006e00cc7228ad515922eac01480071c1a1efc6b780411bf218fc72d805d002e34bc7418ad31da601ac35f813500aa02ec04e8185004e182453b8ce310ae02fc090403795aa000c0148007159e114401b8ad500062b24567804f06b203ac2f2403780d60152019cad500062b240198359009e2b3c1a985e480672b5456480290082000c0668423000e00cc01b85d1008a2b241a98ace808b2b3c076806a806f164456a8003009e050c1a98ace80672b545648003019a024402785a300662b5400180411592013c2d1834f0052012c1658b0715aa001c3878017008a29fc39f873d14f20f2a019c02b185500a65648ad50006013c56881a9159e0d4c2f2400380062b22011cad11c8a111404140119cb60232001c0030d31002656a88ab01be17a2001c0030022338c0018ad51ade175400481e7159d00466b78ad505622b3a004c0030012391402e80411bf200ac6978cf708e231c447287f71ade061c66680b5088a18fc42a8ad10f7e0a6456a85d5041e005c7418ad31da61afc567858d179205ec5f68e5b005200da004cd6f15aa0044567400398e233dc0158003159a338c3e686a7009a01046fc805d00062b343e6802b19ee338c3538b391a5e11c43fb8c95108a149431f885500fe3a0c03a8cf718e2317c0018acd19c61f3401586a7008237e402e8b391a5e11c43fb8c95108a149431f885500fe00243df86971d062b3c35280b317121e0c6a2806100561a943e68c710d2e01046fc8d2f1a8a153c00b86bf0f7e3a0c0f381c1004619740fd85f3042e20dc0198e451cb620ba03acad31daa020c5c48783010e2b3c1038ad508ba01046fc805d1d06017c3438e45032600cc4a1404d808237e402e8b39005634bc67b84710fee325442285250c7e215403f8e831c8e1a1c1c38b890f062b446718acd18be2b540268e5b00ea01740208df90d0e398c3e68e830142) (ReplayFast.packedGroup 6 0x13542f4807b0686000418a8bef148e1a7c4e880a280272b24005800915a600440028ad5003a0c6c0138acf09aa17a45f78a470d3e274443180a2801b2b24008804315aa00245698449000a0b0c34f869d15d60734062834706ca034c03c400b80220024569800515aa001c1a6869915961a7c00580d300f1002e56480850892051c161850b0852002c56480bb1815002e00a800d01d62b3a004cac9000e34bc0018cf708e2001456a801102ae1fdc0a382c31d06002c56786a5134239146a28975048a151c004800101ba229c48786991bf23b0c5658067008621540378445007a2dd40098085004a184a009cac91bf239140a382c31d0624d40dd87cd012a35bc17c8687070e2e2402f80ca8013004c04480090795004e06b80470795004634e80050d3e0044069807880232b240018cf7000e34bc005847119c6106c56687cd067a1fdc3be80b50a8e04a4429869915961a5c6388c5f1d063b0c00980951ade02c45678d450bb21a9423e801100fe2dd400b801900261a7434f800501560334495808c803339140cc80d50075005e564800700062b343878005012a2b3c352869d0d3e011405c8d451ade1a64565869718e2317c3e68ce31a5e33dc0f4854f1bf2290c028808100d20b3c378899711be2402009cac9000633dc0038d2f001611c4671841b159a1f3419e87f70efa02d42a3812910a61a64565869718e2317c0098989159d004e00285d900c6004403f80831d06092a008c06d0c71001e0028cbf006900165678013000a001c05b80af019e00dc4f380e2800f001c2d98019000a002401b869f0796013437689e7017d001e564801900122b545698449000e001434c8acb15a2167400885c7021a043c18e84c30846298c0b08411097614ac5cf805913ea0b242f084eb113100465648019001200dc1048ed5000e000c00987cd000a016c6978cf70d3231c400b8ce3199a351463e86150e561be4293812b0a8e1a9456586970062214c72d8ad11c8e1fec00f847b10ee08ec15c8bed1ade30542ec807d00ee317c23e81990022398c010891b0a3e27344f2869f0dd900864278783010e3a0c5b2401f95922b44048859d0d32004c00b86a50006001402d8d2f18e204ac3e68acb0d2e00c46a2800700321fec1048ad519ee338c6668c7d0c2a1cac37c85270a8e214c72d8e47003e2b2434c8013002e1a94001800500b634bc638812b0f9a2b2c34b80311a8a3b5400c87fb001200dc67b8ce3199a31f430a872b0df2149c2a388531cb6391c0a48021057235bc60a85d900fa08d462f847d033200447318023018e1aac025805500b9008e7238df90a9e20bc3908e8301d201c2010cac915a2024406083b6803f21dc1268bc704760ae4164827917da35bc60a85d900fa01dc00f8ad30892246c0ff86db0a3e1d8425c89d902be1c2a00fc99118be2b246388ccd18fa3054565869708fa007c0cc8e62803f3b544278783010e3a0c5b2401995923b54003800319ee1a6463886150e561be400987cd002e338c6668527000a016c09585470d4a2b2c34b803110a635146978e5b15a2024472380bd003e08046b780b10032317c2ec802308fa01f467789910332398c010401f9592001405e8007000633dc34c8c710c2a1cac37c80130f9a005c6718ccd0a4e016c09585470d4a2b2c34b803110a635146978e5b15a216740488e47003e2d2c62f8bed0cea176403e80770ffe35bc23e81990c3e398c0118020803f2b240028ed5003e1a9400b80130d322b4472380c100320ae456480910d3e1a74026809f13c629a421184e880472b24413881f008239bc738891b0262104c51684230071008676a884f0f06021c7418b64803f2b24009800500b61a9400b869915a216740488e4716b2006415c81a310ed0066564800319ee31c430a872b0df21f346718ccd0a4e016c095854715961a5c01888531a8a34bc72d870f1ade02c462f85d90d3e1a7423e807d1d06013403f81990022027c7318b8913c627a43c182af176a1aa45b28086800f2b240018cf70d3231c430a872b0df2004c3e6801719c63334293800500b604ac2a386a515961a5c01888531a8a34bc3878ad10b3a02447238ad5028a09cc5798b590492082410082bf05921e1405780bd1ade02c440b869f0d3a2b4c76a85b30082317c2ec88311d06013459e819508fa01f404f8e0d03d214ac03f8033071a0392002cac915a216740488005000e02ac0398af3041202941e5400795a216740028ad515a611242f640059592000c67b869918e2185439586f900261f3400b8ce3199a149c31785471a8a1a94565869715a216740488e4715aa317c2aa8853000e2b2434c801315a2167456a823700e6001456980c1107e2f5410f40078cea176403e8235000e006405580df0006004c387899901322054182808c800f108c0038ac90d2e19d469785550486066418b847d01ce35ba003c387000d0066564869915961a5c00180130f9a005c6718c5f18e233dc33a8d2f0aaa3b0c3528e5b15a216740488e47107e006406f8e8316ea007c56480df0d322b2c568859d0122108c57880930ee6171c57e80c0803f090c2118af1070e398c3b98b890b8e2cb46b781e90142032a00ccac90d3231c40018cf715961a5c00b8ce300261f3462f85551c8e0064569869915a2167456a80c1159220fc5688bd5043d)) (q (ReplayFast.packedGroup 3 0x40018cf700ce1a62000c013159e000c67b8157000e00340078ac900162b54003800915a6004426a85e90d3e03040258801000203ac02b80d0801f01bc564800b15aa001c0048ad300221354006869d0d3e37e431f800319ee00140ab8d2f0eea11cc23887f7175e091442a88fd1d06029c00d8a4d001d004e5658698801b2b24008800d0026171c021869d005e109400a834f1836184a00acac900222b5428580050012001c47e800d002600546fc863f1a5e000c67b847102ae1fdc04581f508e60ad442a834700163a0c2f4807b06860c54632806f001d0056564800d0026002c008800915a6001456a8027159e) (ReplayFast.packedGroup 0 0x50f9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000084080001800000000000020044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000084080001800000000000020044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000084080001800000000000020044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 155, 156, 175, 182, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000084080001800000000000020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)

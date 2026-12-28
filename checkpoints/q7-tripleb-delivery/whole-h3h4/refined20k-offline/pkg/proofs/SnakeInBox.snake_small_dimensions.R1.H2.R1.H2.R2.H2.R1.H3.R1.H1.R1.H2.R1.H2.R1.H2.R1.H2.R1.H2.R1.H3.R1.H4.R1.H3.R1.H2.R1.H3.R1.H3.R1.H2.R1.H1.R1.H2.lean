import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1141fb)) (.fork (leaf 0x1131ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234467891)) (.fork (leaf 0xea1942a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c718a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcad8e240)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f478881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1942682d) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc56831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbfd782ee)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e195) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1101b9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xced96242)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4d62234)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15222414809)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x12964b494))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f80e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722d454839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a855)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x121892)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c45682d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c457891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x120810)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645488))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea19422825) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11a804)) (.fork (leaf 0x1762cc5583b) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1171a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635469853)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12222408809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc4581300)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a3144684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822e45a899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462855)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xcbd9031e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb7d68236)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45b899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c49853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc7d8830e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc59833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5d64234)) (.fork (leaf 0x1762ac4d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc658523e)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7506a)) (.fork (leaf 0x1622bc5582f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722d44c839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x110a1f) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x85)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a895)) (.fork (leaf 0x102181) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc9d8c240)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc2d7e23c)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c658c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1f5)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc3d802fe)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452835) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822e45a8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462895)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1181ed)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcb58f240)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1662ac51883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcf597242)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb5563234)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f42e83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f88e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6a054)) (.fork (leaf 0x1622bc558a7) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0x10ea1b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xcd593242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722844c889) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc54839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x120890)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e88c)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3446784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec5983b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19a31461845)) (.fork (leaf 0xde1a433827) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c69857)) (.fork (leaf 0x1962ac45883) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4561234)) (.fork (leaf 0x1762cc4d83b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc4d82302)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x121812)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844e899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d432835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e460881)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1722644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b839) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc54831) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1101e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc8589310)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x114a27)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x122894)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1422644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb6565234)) (.fork (leaf 0x1f62ec5583b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15a6ad558)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc6d8623e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xbf57723a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba3544a855)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b448831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xce595242)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d44a835) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xca58d240)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12620c09803)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8)) (.fork (leaf 0x17e2ec5583b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5121a1caa30a2e1b343544333954e295439d432383421c0c31e8636862728f451443118ca60612187caa50ca21aea186c35906aa0662185c35709560d22183c9ed13de051e0a38aa4860729bc51d89db150d0bf60048a7513d6292c54542f3910e2dac44542f19312262c0c242e9912e22440cd42df94a22aba16ec517112e21b216dc3bf09050b2e48982ca85af0e6c1c182d585fe0c040b942cd856623fc165c91703350b26328898b0c6d0b1e55286c516aa1afa161cafd0e590aee2598476856b22d445c818485672aac47d813b11fd0ab617782eb02e50aae157823c854b0bcc178817285473dfc7c741fb83f6369a150c1fb1b490a7e0fd8da2853b07ec6d0429b83f6367a0e4c1c919690a660e48cb2852f07246584293839232ba147c1c91959072e0e58ca68513072c651427d8396328213dc1cb193d09d60e58c9c83a7074c641427383a63202137c1d318fd09b60e98c7c84d7074c63d4269801631ca133c223184509961118c2084c7088c60f425d8446307212cc1df1829093604f8bfe848f027c5fe4215842a2fb2122c21517d5086e10d8bde844b086c5ee41d9979e08940ec8bc0848708945de424194a2207c4db423d87260e0a11cc5bf14f61e7a11bc2f902e508c632586c2845f1b2431f86a68453184c30a8aba844336fc4108dc083f7366c0008d9c828b051455241ef80f201ba0eecbf517ee02162b680851555075e6028c07012b161c04a8aa683a731dc0d08c788397326464d80ff8cae2a9407f8659154d072665481ab195502866328c6315c230f2005c00b18a23182005c2290142088c61281df182e0884601821517e6074c0e581d703ba07bc0e4800b1f1a3e2c5c1400b80162e420e4c1c9173d07be0f78ba883bb07745db41d783ae2f1a0e5c1cb17ad074e0fd8be48143088c0ef809f042a086c61c8c3b1852308c6098c15180e2ffc5f68bdf045e07640e98bbf17822eec5d780a1175908be5e785ed179508a611181df013e31346278c3d044e30d46118c1517fa2fd456a8bf6844f30f46138adf185108961128bab033a2eb2112c1d3175d088e60c81a91835077e04f82211801027e111822503be07640e98bd117a62f2c5df8bc117762ebc04f8bac844b086c5f04223842a2fba110c221043607ec5f14221842a2fc210dcbd900062f6a10acbe7033e2fa20fdc1cb03be2f520e5c1d703962f120ebc1dd03ae2ed20eec1ef03ba2e9a0f7c1ef03f63e2c7c48b8083f7002c5c741ef83922e720efc1cb03b22f0a0e5c1d703962eca0ebc1dd03ae2e920eec1dd03be3e247c38b7e83bf002c5c641dd83922e6a0ecc1cb03a62ec20e5c1d703962e8a0ebc1d703b23e1c7c28b7c83b3002c5c541d783922e620e9c1cb1742074c0eb8f831f022de20ebc00b170d074e0e48b948397072c0e98f851f062dea0e9c00b1711072e5cb81c9953e2e4a005ca9b170900260048b310015070e0048b2f001507060048b2d001506fe0048b2b001506be0048b210015001e0048b03001500160028acb000d06ae0028ac9000d06a60028ac7000d000e0028ac5000d00060008ac3000506860008ac10005067e0008abf000506760008abd0005066e5508a9d156d066654f8a9b1569061654e8aa1156505ce54d8a9f156105c60058a99001105be0058a97001105b60058a95001105ae0058a91001105a60058a8f0011055e0058a8d00110556535800a82a7299400541519406002a0a7c9f90015050e41a8006828320cc003413f9062001a09ec82f000d04ee4168006827320ac00341379052001a09ac827000d04c64128006825f208c003412d8ffa000a095c7f9000504a63fb8002824f1fd400141258fe6000a091c7f1000504863f78002823f1fa4005411b8fce002a08cc7e50015045e3368006822b19ac00341138cd2001a088c667000d043e3328006821b198c003410b8cc2001a084c65f000d041e32e8006820b196c00341038c6a000a080c631000503ce316800281e318ac00140ed8c4e000a074c59d000d039e2cd800681c7166400340e18b2e001a06fc595000d036e2c9800681b3164400340d78b1e001a06ac58d000d03362a680028197152c00140c98a92000a062c545000d030e2a180068183150400340bf8a7e001a05dc53b000d02c629c8006815b14dc00340a98a6a001a053c533000d029628180028147140400140a189fa000a04fc4fb0005027600384f90009026e00384f70009026600384f50009025e00384f30009023600384f10009022e00384ef0009022600184e90001021e00184e7000101d600184e5000101c600184e3000101b600184e1000101ae00184df000101a6269800880cf133c0044065898a0022031c4c300110186237800880bf11a4004405d84ea000202dc26f00110166136800880af046c0024051822a0012027c10f0009013608580048097036c000404981b20002023c0d70001011606a8000808702a40024041814e001201fc0a5000900f60518004806f02840024031813e0012017c09d000900b603280048057018c002402980c20012013c05f000900960188000804700bc0004021805a000200fc02b000100760028029000d006e0028025000d00660028023000d005e002801f000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xac01d833509a62a9404a8aa30f56169c3e985d7089e0ce422c834086730cd4269848915461eac1948aa503ae041408883a309ca075419c44f389420a1418c44e98f56169c27885d701be1824305819b1576205452289cb138113662e385cb0bf9135e243800309b215842ac8aab0336202c26b44d994a60bc44db865309b206121a0c3bd08550ce6230814883af134c06f84870006066c40588091556128418c41c7803e008c0168339154a0d0472c8dbf066a0ca419e802b19da330c65b802918c609a40e98035187a008461381dd048e09641338c3518922f240ec821b042a2fec60882651862311462f8c6f04e6325c0e581c91982335401d8bbb04862f34112824517f230341318c2d1882316c636826f192a0a2414c8cbf19a233ac67f8c5118aa31a41368c9104fa0a5c65e8ccd19d233ec68b81d7181209746158c3f18a6319c1358c8d04f60a4c65d8cc919ca33dc6898d2b19b6337c6798d0f1a4e350426d84471c2e00e40ce8d7f029a051c260806708b211542308e031e6e3ddc07f84d3154632dc00187ab0b4e175c06f86090c16363c75b84f1038e27644ed89dd085a0f2c27741c79e2a2a8c3d58d710b4e3cbc77680ff09a638b47368f55012a37bc6f080191ba6000c24384e703360444272881b08da34146848d231a7a355c244844f0f962a9c69781d1038e34dc6a18d531a9a35b46b48d7d1af6362c6c48d991b2e07ec1508dbd1b9e377c6f68dff1c2638a471f810d0cee1dfc0c28d590ac203345558e451caa39a473f84e91e82124c1e2848289d32a8c3d58d711c5a37846b18d791b0e365414f8db909d2372c71d8ddd1c4a37ac6fd8e0e89d3350c55187ab02223c0c75484d31d322aac7228e511cca39ec74a8ea51d663b04274863f0c8212840da44e988f62a8c3d58d711d52134c74c8e2d1eca11246618de1190e1a8464486770efa09d40c2828f0abe32e468c8cc71a3a33746998cf11a92341c6af8d1b1aea34c46c28d471b26357414e8d731b6a360c6e38d911bb60a6c6f48db11bee37147058dd91c42379c71b8df31c9a381c7308e1d1cee38cc7488e491d4639747588e731d7e3a3476b8ea11d5e3af47698eeb1dfa3c3c78f8f2b1e6a3cfc7a484a71ea63d6c7b18f6b09d611ec7b28e8307063a1c1ca8e9d1ede3ab47ba8ebb1efa3b3c1518ee71ef63be47b98f0b1ed23c6c2748f6089df13bc234819a89e329dc52587d1151511a62768abb08d227344df44ed89ca26dc4e684ec89df205427289b7139613b65258aba821b2a8c351810d0d4113ae41d894c89d33ca47ac8f331ea23cf47a244a79e9a129c7a7411182222a8a273c815027a13964dc8b7713790f9607183e4821f044c087869e89c717242e685fc87cb0f940cd4105820a2a8a270c9830a5e113a233c467154d137e2d1855689bb0e545554111822a044434f44db80460cd455180350076008426843b59a920ed226cc48706be201c55584d789420c62269c96712ae0e0a268c3e10886259c1c144cf87ce110a265c49302f611f21f2c3e5027e219a264c5b51076175c43580df05d1131e249847c898b0c6c583831c876b11ec6b58d671afa35ec6c58d891b32365c0fd82a11b7636dc6e78dcb1bbe37746f68d631bd637fc6bc8dfb1abe384c6c38e0f1aea38a46ca8e251b0a0a7c7208d931b66395414e8dc71cd236bc6ed8e7f1b8a37a47498dd91bee3a946f38e0b1d6637cc7108ec11c0e38f476a8e1d1ca23ba471c8e651dfa393473d8f0f1cc23a3c78f8e771d463cac7458eb11e6a3a8475f8f3f1d5e3b4475e8ee51d9a3be47708f0b1dea3c6c7838f291e2e3ccc7938f3d1e623d2c79d8f531e8e0ed21f2c0e307c9130e0cd82e91072200443644c1954a117c0a344bf8d961b3c55d441d9e02107478144bd9e9a128c7a7448b93ea10aa244c87510fe21aa243c86916de219a23dcf5d03823d7a238c655136d041608281070d3d1136297844c88df213c42e888688db1c5c38a818488d70bc45134469948a26642058abb13b21b94502446794a6195439d4431919e10c2232c79716ca1e72223c021006a00ec0118aa3088d114644a89d910d5113e2fb8b4b0bf111363e785a70bed112e388870f03090ed67ad8f510769112679189dd1e49111e04283e1087a110e3d585a70ba910f64b3843b963a0e0a21bc5af0ba90f9e4ab83e681db03b435043658f560d92218c8cd030905360a68aa488272a9c3a28b630e7910464ee83c50859103e073810f0335103635d8b590d79102e44988951575101e4048866880720e4402840310d1101638782f1030a206c4db440393ba1ffc200c3cb08590fee2ea8b4b0ba50fe64b3895707090fc655183ef0c7a18fc0c2819b1082200443443ef95461a845ac869e81d303a4174819b0276219a1f5ca47149a2aea1a8c9dd06a22ca421643b7955e05ec1db43e792c2259c55582ed07050f9609d819a83fb350c0fe8d4487c722145b7888287c31eac1ae435193ba0d421dccaa30d3e21ac08982e8859b0b3455543b7891e11fa1dacf631eb23dac7b08f751ed23df47b98f7b05450e8e553870b14a61cea1d0c8d103090df63858aae86eb0704263436f878a0f2c1208aae86db11ec557436586ba0e142d389670ba90d7e41c880510d10d764ab85b50ba90d461de84308693066c174881311150d1e55280fd08b2) (ReplayFast.packedGroup 6 0x34cc6cc8d631af635240fd8d791b12357c6c38d971aea36541508d85053e36f46c98db91b9e0a746e58ddf1b6a37746f68dc71bd637fc6ed8dfb1c2637a47078e291bee389471f8e0b1c7639547108e511cd238dc7328e4d1d0239847498e7d1d4a3a3c7598ea31d823ac475f8ed70aa60f2c5bb8ec31eae3b647688ee90899154e76289bf1da212ec7758f550899154655781e107ce2abc2908aab05da12cc2654549804200d455187ab0076008c1fd8b1d09a51516556853f878a1202265c5211556132c55745359cda0d6c73745339e023c0c4e889d30335141e30589868a070e541c144f593b2276c4ee8aad085a11544c68502889b3bf4299443d92ae10f21dccaa501fa052422c8aac838f066c404890281970ee406581c7154600e401d80350006008c010819d082207840658021038e008c01c8aa3033a000c01a803b0772104455689dd085a0f2c4ed89d907f22abc04a83b30c12182c27d844d09b3260455d897909932abc1c083dd1556231451a848994562d94518441187f22a8c3d586730a42043455584c907bb0e1458c838087730084011803500762a8c0e3836483c3104455641db9c7e39520eaceb5035e3ada0e8cf590a0d032e556801f0046071c26c8aaf007200d4015803b0042000c0ce853515462abc20883f9154a1eac1d9852101be2aac29f883b12f221ac1dc82e901961f4c3e5814d028e2a9c576846103c20bb40e840cb95462abc20887ab021a19dc0828111107621ac4bc85211556025424380cb089e122443c854915461eac04a8aaf154a07340ed81d50292116428284f507ba15122a4caa70e7a1d1417284b50e1a152427a40cb955e2a940a6814715da118409281850196124c1768543155e05ec0f0847c8a9f25e42a6c2f70701152e243819b05d220244358aab107614fa2a4c3d108ed151658d847e8a871d14553440f878a11e21dcc86b1122103c1dc4125903604944de453f85da0e02290caa30f56121c1af88090ace15842904535899e2a8a299cf411ece2a8c22481111e063c3c78f8f2b1e6a3cfc7a48f531eb611ec7b58f751efa0a8c7bd8f731ed2141c7ac8f511e8a3cf47998f291e363c2c77c8ed91dc914160888105137913be082853c89b306740018021003e008c01a803b005600e40e38aa309b20d942608aac89b32ab426c8021004600d401c81c70006007c01d802b12e225e44c0838105c20bec55584ee89832a943e9814708aa1174260814d15da0c1c07f83f915461eac1d980df0bd617a41f1881b102a066c29983f9076617ac2d386770efa14140c28aab019a0b8427583808a6714fc086450b954e067400885430806112a277c3f9012a2a8c0ce87ab0b4e110c1d9851f0ac2182429a8aa51546067400884ef04aa119433b8403030913be5528aa3029a051c1a380ff08aa1184178850b13b2276c277450b95460d7c2858521830a066c33b810c89b32ab401a819d0006008400f8023007600ac01c81c7012a113c26c854507f22a94551825504be07540a487ab0b4e110c1d9845908be1154230846501be182430584f10cee100429989d913b6277427d8abb085a0f2c27489cd1382206c23681850a721584290454587f22a8c29a844289b3025422783f9154a2a8c1b2814d028e136407f8aed08ba115423083b301be14fc29e453b87f214ec28fc0df0ace175c55585a90a3d10165538a530e76032c2024543954e06740088a530e76194c0c284039036100a2a0c2e1155514ce243810509120ba40cd85331119100655184430766037c3d5853d13b2276c4ee84010a0514fe4ec89db13ba1004281c3b30c16182427885028a7b121c24484e709ca04440cd45058766182427885610a0a0d7c0c245398b6a29ec3cc453587f22ab455187ab154e1c2c552853513ba0d44216842f0796118452983a30ca619343a080e105d2066c40a89c1027a14e4437453b85d2066c40a888d0a7320ec41c8381030a0b8429bc561155514d62438aa70e16294c1d18741020a0384174819b10d614ce404883b0a432aac28fc2e10701071e4c181c68a170cd422389bc88f711ec7b1450788f63d82282c9db13b225842b083b305e2182c281c46909d113162628aaa8a0316a42eb44ff8ce2194419144fd94ea2a2a27dca4b148a2aea0e3c1c7012a1132279c48d0901136e2408af708ed111e09e814110cd0ece3d585a70bad0cd6097813110cd071e1d98aad066a0cf40e38aaf088e0f4423b8af70901111e0018039088e0ca419a81c7155e00ec011802109a62a8c20884870672136c19e84f30336025427a80030072111c1948335038e2abc01d801f004600842698aa30822121c19c84db067a13cc0cd802b033a053418381d089f31d2c3a244f595461eac3e981050222113c24484f5137a13de440887910d5074607f8aaf012a2a8c3d58111021a19dc27a89bd103612240c2844f0ac21f2c5558aa70926074423e44f5955e0f7423b8af7090113ce55785671556124c1e284808673202c4048aab091a0c620e3c023154a008401a8039066a134c194803b09b602542238aa3033a071c034833913b2276c4ee8351085a10bc1e5845508c213d42d387d309e217f422786090c162aec2348a45139a191c4e0881b10ea21fc0c2886f0ac213cc55544f580d2134c00184e88673071c00f8023004200d401c84db088e))) (q (q (ReplayFast.packedGroup 6 0xf744bc83b909ee026427744f7889e130455644ef89ee13ba184c0210052008c01a8039154600ec00183088a0715e43a044fd8ca603b219ccb3b0c010c263d5806987f20fec24381fd07ba147c5558809033500a65518039006a00ec0018023004200a455781e10f5601a4184810d0ce50c265518aaf03c21eac18484ce80d3008401a8029004600e401d8003033a01a419c8aa3155e2a9426783e515462abc0f083e70f5604440868059020a122a279c6730f3913a64818aaa89c327c425344d7903e27b41f144d1877e13ca1f2c3e5155912d609289ef094d122e5518aaf03c2121c55387cb0cee1484555848b0afe061409289ef094d122e55782e5154e1d1439e870d096a131a1f2c3d108b210f219ccaa3155e1eac0f084cf0613021455783e703fa2c741c183090c0a0eca184c487155e066c404833915560c9c184854483fb20ec2d4886b0bae1814174412b824604ac43441d787ca03a42e94029954600e401d8023004206740eb8aa7005207f426b80cd09a203343ea89830a5e2ab41d78b1d09c2134c2bf8487030a04841f183bd0915135e55387d5130614bc12c89ed075e135c2254467954e1f542bf871108cd135e40d83e289a32a8c36486710c721a92224caa302221eaa0fec02903ae000c55387d509c215e40fe4067892e06e2014c1d7154e2a8c011819d154a00a44ee80cd155a10b421784610796294c033864d137e26dc08b881b0801019e55187ab00462a8c0148aad13ba10bc4c18b1d00ce000c01a803b1546008401184d3155a277421683cb085e2a9423089d913b603341fd84e88803112c12c8b450e7d0ed62bc857f03360ba440a888d06a326dc41c83108617108c55c4259954e294c326873b0e8615fc08b80ec849b1164556410f954a0534576814681db294c17880cb93762dac4df4059821e2a8a016c0f301d900a60eb8d2d154e00d461e8021184e077400f8bc900762eec1218bcd044a09145fc80cb180a302412e8c2b187e2a8c01c802918c600b470b802b004606743d5870b0f960ebc02c8a5309d501665528059155a1184253405984c207547978aa309a202143e58d8113063aa42d38ced198632dc13481d3184e2f240ec821b042a093412c8267186a30f462481dd17f630441328c31188a317c6378273192e072c0e48cc119aa2eec1218bcd044a09145fc8c0d04c630b46208c5b18da09bc64a8289053232fc6688ceb19fe315c634826d192209f414b8cbd199a33a467d8d1719b6338c67b8d131a5634fc3858d051a1a349c69d8d570f5635c45528f65089237bc00c8dd3000637847018b1d07620eac628835109a63ddc629819b05d23a641d9852101d20cd4223848718ce0c2c4358609155639147378dc11e062004405826b1076363c76c8da9191a3a0c1c18aad1e2a129c25e827b072a115422c82931ede100477684d7197603fc5ab865306560d5c664814d1eae27040c28e591572337c1e5855f04a201646798ec31a3235646a18d091a4234746a88d371a6635341da44d1963a1342275caa715460414087874289cf1f7c27e44a7894e2ab2271c5e30bda175a26ec8a70a0d129e2158b25085d0d065568457068111362f185ed0bb910f62158aac86a3035406f85fc84c33cdc0df8f3883af00d455187ab00d200ec01181d70006260c2978aa30ce61f3c2d3826106a227740668aad085e07f403389f5059e192c364846f09ea1b121a8caa3130614bc3e785a704c219cc08681fc86172c741d784d3066a0f8a0fec9830a5e27b40fe426181aa037c30141fd833620541d783e283af2a8c01a803b0046008458e84d0819b0d445564069819600e40168e17006a00a4015803b0046007c010819d0a922a8c001855115462a943d583b9130600646e980030b4e0334575825504c2094c0a4846513de0b3c33b8aad08aa01a406a80c905e2061441c881b110622342f182e90766217428240699546169c2328aad130601a42788677000617f427185f70c12182c58e83ab03ae27644ed89dd157613ec21681c1131a2ae427489cd1382206c23681850a72158426e838283af0eac58e80df00d20214001852109de2aac17481d710d60d5c41d8503157103365518aa50f560ee44c18ced198632dc631826903a6309c5e481d904360854126825904ce30d461e8c4903ba2fec60882651862311462f8c6f04e6325c0e581c9198233545dd8243179a08941228bf9181a098c6168c4118b631b41378c9505120a6465f8cd119d633fc6028c0904ba30ac61f8c5718d209b4648827d052e32f46668ce919f6345c66d8ce319ee344c695814d028e0c1c07f8067059e10f41d980df0c12363c27a84870a4214f42738aab07c6066c40d810d155a19dc0c280c9163a0334249817b09660f1424140cd95462a943d583b91306051c1678307029a03fc29e83e31036121c273819b021a19dc0c280cd00ce35fc2d38cdb198633b465b8b1d075631446298c6704d6323413d82931976332466f8cf31a1e349c6a0844f0efa13ac6f08e83070607547168e991c063ddc79782211dda35c47548aa31bde121c290853d09ce2aac722844f07c6066c1ca87cb103e208440d810d02223dbc6978e59061611b45568f150cee1dfc3be8d3b1a0a11540c28d591aae342479b8ab90abe35ac69181fd1a3235f469b8d51094e34746c58d4d1ace) (ReplayFast.packedGroup 6 0x38622e5c92f1575172604a80930b8f1cec55345c587022b741c445af8b7e1e4a2d1caab05c20e4c18f456d85d215b40cd414b82962a922d0ca3b146e2aea26dc2e1070d10ae2198b0f08550cce14184a107f909ce48a8911157509a61c683ad0711099655385850665091e0cb819502e5089e2c285f68447136c55741df954a195425e41d381de13020e5c19d0a110176025805d02e50726553864d0e961cfa04fc35706a62ae2005c2730b4207240e58215192e074c13282470016027c0ef822318e631d41138269185231942e28bf684d32ff460a8269185231942f08c0684d3308c6078c21186e31246288c5c848f091c618826901423112132c269014209946248c5f001631d22d0ccb7198109ce66a8cc284c732dc65f421584e6098c10d8c5f042a0994625426398e2086c6288c58843708546238c45044e0764616421583b2091c61941d984c616842d182150436167c0ec45a383ba2fea2d0c58f1815167e5e48531179516766c680071b1d166e6e980051ba916666f0883f1bc5165e75389831d51124679184451e490c1e1838f4f09223d32183c307155d16567b781c31ee1099e7bb80091ef109961238c3704ce163c0ef8c12848f09942ca81dd048d16562c78c0e8b272a9c32a87c90e8516466a182131a89163e6028095180d16366318c650c42186c0cd43a3954e19543e483a28b1701ec0374589835206622c3c9570a3221044344571851a0adc13b456f8c961b022b6c80910e115564af895b1575154e3a6874b05d1107e780841f1e0515462d2850d0a11152e46185610aad079607f80950e7207922a4caa70af217e407387408a8b2a9435f853d018a066a29ecaa5097a041c35f44cf954e133c04881988a7739b47378535126e2aaa29bcaaf144e2dc4517423785ea08da0f6c1ed154d11f623e8aae8a4316fc3e785f68a3f1a8c551450b8bf613b4283c607033513de0bb817902e513d60bc806e8837106420d819889df0f6c1ec817289db17ec06b85f689cf23ec55544d9891a0f1424144cf83ca07a402784cb83ea0662264c9331272066a260c1b515a206e2222c445155912f635d8aa489172ab42198b13085911a64b48977157511861e5842c882715842ea44118dda1ba455d44058dd61bc455d43a191a60e82201c6770e2a1e521fcc84103090ee655384670caa294c17889b686133d5425d8f5680771eac01d43079e9a3d3c25e8a3f15550936174819b100221ba0fec6c316721b0209ec7cb0e161e62034c9291246066a01dc6730b4e1f3c2324039900e00d6250831680572a94183846115d60522014c75d1575008e40a84e5004327144e58aba803f2a8c01c80350076000c0118021033a00a400f8aaf03c2133c2088023003e2abc55283e50042008c01a803b007200a400f8003033a2a8c55781e10f56133c015810507f20444086805909162a8c55781e1099e0fe42908aab05da12cc265402b87f207f42a583dd0ace2aaa00fc021003e00a4184819d0046000c01a803b005600e455181e10f56133c09e80690772104c064824c88030ba44354309827a0c221dac97b09cd0d966798d0886a3350c0fc8d44827b00d401d80210052008c01c83f915461eac1fd8003033a04f40668410827b0084014852f006a00ec01180391546000c0ce89ed06a227644ed89dd155a10b421783cb027a1b2432583650c961b244f6852f07f21eac1fd83b308aa1824305846909da1f7c4c0881b0d8e113c338840286cb1b04339413d954600e40ce80210046000c01a803b00520d4455689dd085a0f2c21789db13b227b429787ab027a0fe41d9845f0c1218143058449033620544e083e313960d9209ec13d076a1f3a09ec9ed006a00ec0108029004600e41fc83fb0006067409e883b10720f7429b8184827b04f420085d6880703240c2413d8c0a11240cd82e9102a21bc09e89c088030084014802300720fe4551803b033a00442d485a307020f740c282fb08062aaa1dac671061d0d964c08aba86a30fe455187ab07f61042184c021003e00a45518039005600ec01a80030046067418489dd019a2ab4216842f079627bc2608aa714a60d4432689b7137e206c08b840086a3008c01c8aa3061203340ce8021003e000c01a803b005600a42608aa714a62a9455689dd085e117c4f7842d07960d9420280d501920ed40cd82e9167620541a88888880b1f2c55380230052008401a803907f22a8c01d8003033a1eac20286530a7625e41c083dd05f62aac2b0850a86cb00840118035007600a4551836489832a8c55684c907f22a8c3d583fb098113261fc8aa5076618144ec89db019a2ab44ee842d079610bc4f7845d0c12182c22484c9102a27044e58abb130213c2264c19b0f561154277825509b20fe41fd8aad13ba10bc22e80cd13de10b41e589db13b213d4278810b15762704264881b08da14e2277c14d01fe11a44c084f08893182430584fa861300ac010801f006a00ec0ce8023000600e401483090772112420980c90499112601d8021004600d401483f91546110a126c449049a2a9225ac97912991126553864d089203b2209caa30f56041402c84b508261f4c08744b5954e294c326805902221cfc38880ec849b093425343b995461eac1dc8111021a04141fc83fb090e12d427780c9030a19da277c3f915461eac1fd85211556)) (q (ReplayFast.packedGroup 6 0x20c18b4725891a120a382c09300ee13d2358c5b70a390ea61d4896315551abe15f82c102e51ab6205875305d104b60968129136d0c0e73d8e7d0a6a39847218e4c838725540e187b906051aae7248e628d53387471946a79be6381a2cecdf31c1916662ce85988bdb35246af459f9a9235922cdc28f1a65165668e8d3289fb347469c427584ea342214dccc919c909ee6648cde848b08842f68e1e844308842cd8e0884430884122827b053636c2110c2211be9091627e82450d6235da27ec4df0d5e358226fc4dd0d5a352a26ec28f0d5634d2147c28f0d52347a147c2750d4e342a13ac26b0b3e33d2135c26b051e33820f7c19f00260a940f7426b84ea09ac66541af92ba06bc26e44918cfa1f3c2dd8792860f233c2af819f0e0a160426f429980ea01b427e41d983b20a62112c1d918aa08942ca8c6a84eb076413a849118ad098613083068d77098435d45978b2e1aea391ceff1e211c8677e8f108e3b3bfc787471b9dfa3c3a38cced51dd51c4e76a8ee88e0f3a4c14f47039cd63a0237ace691d011b867358e7e8dbf39a473f46dd9c7e395a36dce131c511b6670a8e288daf384c71546d59c2a38aa369c2971bfd07ee6b581fa8da335b40fd46c59a823552361cd3f1aa91b066a08d568d7f3454694400b8016340214ccc5504e9076614c81d9185d0a666158c4284cf3d9c13342899eca099a131cf671ed5090e7b28f6a842b0854674400b842a002c675421b8486333210ac6bf04c60a64144821b042a325235fc24319a51af61218cce84cf3da4133447b9eb611ea183cf4b060d1aee7a483068c373d1c30d46b39e8a186a130cf2104c1165e78f82608b1f3c6c2c742a19e2e0a8214fcea5053d0a76751829c83ab3a840ea85971d5d07560ea8ebc8bdb38142cdc2211be10a5e6dd8296852736dc149427d9b6609f22cccdaf04f5088614d85990b3636b41108dc28b37166c6eb45998b3237920fdcd7d03f509b66bd826c84bb35e412e459d9aea091214dc6b1053616746b985ed1b0516762ce8d908d633574357cd470d5b34c4355cd1b0d53341c353ccf10b3f3374147c26b198d09d6634822484d716542cf828f04ea3224633826a8b3f32dc65c459598a612466158c3e83bb2eec0ee42a397720772133c2a304ce16547ba426784ce3df2151c2a3092216547b9449184ce3dea130c2611e6a1244795426184c23cfa2c7c58f1e661244794458f84c23cf2150c2a11e62124479342a184c23cea14fc29f0b2e3aca14fc1d51d810a7614e85971d610a760ea8ebe852f0a5c14e82211b9d0a762cd8dde852f16646f6429385260a5c1108dca852f166c6ee42938b3237aa13ec27d052608846e342938b36376a13ec5991bd109ee13d827d0442371213ec59b1bb109ee2cc8de683f707ec13d85ed1b1509ee2ce8d9884db0a8413685ed1b1109b62ce8d9684bb0a7c12e85ed1b0d09762ce8d94848b0a7412285ed1b0909162ce8d928487090c14b821b191e09f2121ccb719790896112829304f609b46454225996e32ea0eec25d0b1e077412282250486167a352cf2d13de3cba015c9ed005503760d080f701b9172e7368e6f0a76172a2aec001108a206c3ff4557833e15742ab456f954a1b242b7406f833e01dc03745af8f9e16ba351c98312760e1a2b8c0010ae11a8653d85ae8a97067c2a5453f955e123429f4551833a154234fc19f012601ba27ac19f09e91a760d7892d130d104e0d080f901b90ed62d68412801300241da454f9306153a278c19f09bd0dbe1de836e88570024278422f845e2a8a164c1a105910d362158aac86970d2c585834c8d37175c5a085dc805b00b455144ff931613fa055c1a901551a6635f8aa488ff11fc557447788ee2aba240c481155d1a5e3a18aa68d1f1d04553468b8e7a2a9a344c6c315491a1e3548aa2862f0c5c555468380021ffa0dfc1bf14091a060028836899b070c266467f91fa2aaa17ec97705f909de00082768cdf23fc55545478006151a336c1af130d19ae0d080dc862b0c54555431986322aaa18dc31b15550c7e18f8aaa877706bc1dd431d863a2aaa334c1ab0cdd199e0cf806e80670674019414982922a9208ec1ab023910ce2198aac885b10b4556442f885e2ab231bc1a10c6d07a60f48aa683cf079c5534271800e09c20f5c1eb154d10d621a8aac8ccb1a9455146638d3e2a8a330c6a71545197e3508aa28cbb070c543465b94562aba32cca2f155d195e0048a8a8c9f289c557464594622aba321ca2d155d19065148aae88f311e4557451d833e155a26ac00909a909be28e8aa2843709bc10d8c6d18c61834632421b98a2086a31dce6d00d239ba31ac79516ba1e6215ec7ab08050ade15b82bd02e514de5578a530e1614da319c7a70ad617621cfc39f12a20e12318caa501ee0512317c519076518b653d83808c5733b43688cee8c530b8418683208c4f0f240b94509833a20f4296850884632a9436482308c4b2a94163853d0d9a066a311c92d126a2aea310c4331559167e2cf8bcc8437086c62c4307860e3d4a30dc3071ea107760ee8bf88b1f163c60446158d7a2a92309c0b70302162a0ddc1b715d206ea169ce1705a638622c5c19f05de162a2fccd430ea235122f8ce6d123239ba2f7cd430eae35122f6cd810fa635fa2f0cd511aa6350c6a28d3715fe34ba2e8ce171132) (ReplayFast.packedGroup 6 0x1a9445647078b4e1e7228dc6a5120a146c7138e3b1c42208a35ec6a5101d1666482870685431a9415041d5920a0752151c2a30d79137e429859884fb214c13e41dd8546077426f8d648527214c14946d390a61b4a10dc2a304350856151821484430a8c42981dd0441166e15181dd0b35137615181dd09b909160ee82a310a60914719499b83ba0a8c26f8d5e84eb0a8c0ee827484d70a8c0ee826a81430a8c0ee80a0851f0a8c0ee828f1a711afe00586be8b2f1a942cb42618d4a098235dc6a50d75163e352858e8e33146c38c47138a361c4a14ec90505390a7e4828e95053d266628d8ecc9323146c768498f8b5a16c40c2480d92ca1972142c80d050a2aaa07dc0fb0cd52636555828307260b8418b4987955606144a5880509cd1db61a88d508a17025c291850a8ed31db43b4819a930b0ebc1c0497793de10f2439c81b10e525a633f8b670cdd252e46088c30309251e22c80f90289250655582e1061a131249fc52f13da220a49dcd430422351249bcaab0106128418a44db872e136a49acaa714a6195434b492d95560e5c262492b98ca18346314929984e16ac61445039556391429a8502924b1c2c09e87cb16b61e4a491c7b70cbd24760ee82a304d60d9413a862b19b52466423891592e62532489caa504aa244607e814a8f2f1e5c3cd85bb08d90b4e1698e0b1bde37da375cced0dd62a8a481c6a51df622ac39186bb0b1e11ec35981d112051a2e3458b5f0b8d07663e5870903b1241e41c883d03092406157839b087710ec1c24857930625cc1ee400b8546330c480800a8a372ab476183cb1d890a8e64280ef190d07760ee851b0545214e42988571555241674c89671d2d240e7b682669203086c10a45b98b7215fc28e45bd8b7a14a43ba4055816a209200fc055003e00ca268caaf095e13422a4c3ab07150c4655385790a92171c295831091ff20044088682826f04dc4df434f872e0e2a14ac295075e0d3a061c0c3154d23f631e865e8fe7181c28a87f311f72cfc2eb48f98c12182c55d48f78c0a15e430048f3955620342b584e691d32d0427448e5810a15ac26248e38336149428548e18c0a15e42fe4053803e014c0194837875e260c17488370ecd13c62bf84f091bb1edc28c83fa8f6718243d985dc827321ac09c886891b71494227c585089d10362068aa491b3206c0c248d7930208a44b886118822151a09bc137136d121625484850905183e308860f1575235615c83af0b8920d61748834904738dc7298e65104523165538a5308c520ce4198870917f225c42c46c98b0a1d1a117caa30d9218fc1178b370d0d22d621c8ab891631b240cd48af8d961a62456cefb0e46203c455cf0b1e1a10747768ef49007200c341416599da059467748a7867e3962451cd430eb63512450c62b19b609ea281ce4d1cc239da112caa705d2154c28141d98afe171a050c1d90142089244ecdf71c15226e67686e719dd2266555807f06b213121b4ce6d06d239ba43fcaa50c9626fc08a868890fb3b8477a475f8ebe066a43dc2430511210655281df0caa2102324cd191a41044e5528aa70c921a5c089868890f3123c241487781ce1d54205869d157521d66a1875f1a89132673684c91cdd042634781090b8d038e27480e309cd21ce402868290cb062c0c6817290c705fc0c0817290b7221c5b4888890b3145c4ee87fc90af36a41428daa90a736a44068daa909b350c3b48d448c7318e431b484b94aa161413281090d1d21060568688906f260c29282f290471c0c18187071d1e1c4c14e8822905b1d244164835833615b44048833966e21ba231caa70e961f1212dc25b08c61352418c19b059620be409890e905b1d3c55d482b9cca39ea414ce7b1d1d209e55682b90fd120961cb838290471c6c768880f1dca205e77c8f0a901f165c2c7847b0d66090c0e8828890171d340cd480784b62ae2338c6710cea06123ffcd211a6d1ff64358b6710d91fee2b1851c8ff32ab422c843c8fef14bc26b47f58a220612061c74d0afa1a3a05fc51510d602fc0618b3f0bb50b362af851c822f045c0858696838f2aac16682cb0ad2071a3f9c5150c0e176a3f8c6050af617f23f7caaf03061fb624984788fd31fa455647eb92c214642b587b70ba91fa622f843c8f771eac3dd40bf818602fc2eb47e78c0a15942ec47638ec62a9a3f2c7a509e51f8e23b84b3154d1f8605780b302e51f7e3d287770f3d1f764f7842e8fb727bc22f88828fb306143d481ca8faf064c0c886ae8f8b193434b47c3812a17da3dfc7a50f7719cc3cf44a3891a128a3accaab05020d5418f46ad85d21d6435647b98f262d6c3cc47b58312061c35747b18a1e072a3d7caa703e603d40f547a98cfa19ec0c2403980722aaa3d1caa513d21b3c34c47a184aa08aa2a2c883110e04c42a2478b87ca2a923bbc6790cee06123bac51103951dce1e183c102e51dc607c866a8e0b0be405787048edf036407385fc8ed7159c30285d889f32a9c32684f88ecf066c174881511191d96220842c8ec715e43a687578a862d5c347475382b2057c1864745831603723a1c233016a05d411541ed8ae6155a0f5caa703d62b640f644a389461902313c3c70c4d1d065298aa689a31344557473f8f962a9a39ecaaf096611dc39dc193032205ca39cc27f04ed1cce3e087a10f311cc607b866a8e5f)))) (q (q (ReplayFast.packedGroup 6 0x211c2864af38c4e10b2479c815111107fe6a181ff1a8905064c183af13da20544fb814111090e961d288f295e32ab41e2876481bb039406e4aef92ae259c1c44aed92523144495826a936b24a44da4a9f9a4634dc54f488f8a5e25f44474aeb90e6383a574c48d078a103c57d848095cf0f1417b887895cb2c9c23e46fd8df61bf40c24843878a1b122dec8430b792b8e2c2890e95c31ef41d78ace92670e441c248f395560a0c49b436386c624cc47946358f4e18d256fc25d1a9a358a429c50303a900fe18b803f063d09b6555856b15b10976429825c83f7214c3608d3d03f635443698d670db609b40ed88730dbe383c2cc8e250e3638ec54586bc89bf214c26f4add90a609b2368c8530da12b6e42981fa8443214c110424590a6091256ccaab147a139a512c5a914492b5e2d48957129923ce4798198850f0a1c13b4ad5852e1a9476c8ee095a725e42a24ad181fa105a567c39305c20e2a566ca530ca604da565c44502722b2628c8aa2958f258428c85d4958b2abc51e88b70cb52b0e15c8ac188be129a189caaf11760c4a55fcaaf14f623243274abd8b4e1e9c3cf4ab78be23962324cd510bc217e43244ab58966194c5534ab385d215b428b87fc956312840d943cb87962ab2554c52915252a8667686ef19dd14f6552852f0f9e14f2452ce17114a386254fc3511a9910262048eec93c73c0478189d313c519863438b370cc12a7629386cd0d312a6e002819a953307dc0f88ab894fb194c31b476b94fa2ccc3b546178c2e187429948539ae21cbc6b7421590a6085454b8ce2842b085467d4a9799da33bc66d8af119b12a5671782fb1c59278e78089e31e052a4e2d887b095230bb44124a8f8182066a39fc7d3045605d439f4a8d8b6e16ec0c249498ac21472020c98312e60e2201bc949107e0e0a018c037008200c40554a8b9ca23c2c7328ef91cf6291c5014a8385c20ebc5414a8999b209ea541c2a71505296652c865695032a942978a808f4305d43d04a878fa609543474a858b4e1e7a541c39307112a0655287d503bd29fe05a890094fb159c30285da87a70f4c1ea87bc889f25f42274a7582b6058c1864a6d9a8608346a2431d95560c7456b831e8d8b2abc247847e8d831b143608d431a8a34ec6978aff1a5926464a888bb1299037e2eb80df0ba923f6072841291af0bd44c2487795460674019818504de23f238cc75d10ed1c4e29288d6853f0a7c38c427d853e1c4a12ec25d04f9214e10a8cfc8e33264438c429793223b9a149c29310a60a5c7004a33852637f2439c2931bf50a76748829c8f7b02dc519472f8f7a2a8a146c2b702e6189c1464707846602d43d04047955612843974045808e011233ac7cf0e0d16f633a85bc8a170234285484b907221ca3f1c84b154d17ee2d387c10c1217ea3c5c6730f1500e640280388e031bfc55787010de61f8a27ac6fd0ac61ac21e0c2e70e160f040498aa687831c2c553807b09e90a461e082910e711d9655682af0ec907be00681ee8aa314a42a845098a2214224f1c42713c515c61e382e304fe15c23b8c3d50ee125a64b48aaa94d7063405b82f90d3d07660ec8aa694d31bec31e86770c6d15ce37e85730ab61ac2375c6eb19dd0a6e151829a8d171a2c553464594a21912533caa30a320fbc22286270915299651e864294c7114c22d8a4094c302e41c14a5b89de09da527c5b5149b1f2438587ba949311042164a479d1e0a72521c52f0979290611a822d157128fe28c8868946702e40b94a31916e2aba517c13703350f3e11981b6879b0f341e78172945b02dc33345998b321c4a018c02f006206da4ccce7703ab266474581d4808733b40b38cee808300fc02181b6806f00dc02081b691631b344584a2b8f961e7a414ce6510520a72514ce17162a38621fcc84307f111fe5578479163e11fa513c979110f14bc4434a2592f2254c4a64a238dee160c1664a21954e34b42fc8a1f9a6e3532491caa30a32248a50cc0b70d5d132e0f984ca942b124c24148c7918e232c0c245ef9a8635142f78761157522d621f88b48bc3354c2f08d2d1a6d282e17284b309b10a3614682e30e7128263db8a068a1b14b433a81cb8a1a072a451c8a310ea066a284c6750a11281e4ab85190bad154633a855086173c04781841f06151da66a187691a89277e17889de86cf0d9c1ba49e3884a06644e889e2940b39ec7858e8f1df20a74501c9911dc92806582831a93ff2aac14089fa93fb170c4f949fb95560c7c569831893e701c403589f293f31f2c2e349f793822d544dd49f58f4e15ac2ea49f38f4a1ddc3ca49f18e16294c51949e980060d8c0cc49e781ca06ca4f1c0030335207640e86828497092c0d9424193da09024f0c95912a20c5a022c04501ba1d021f0c51907c1277e5288a3293bb170c1d049d78ba23882457ca530c9d1f1e55287c7115d2756557818f0575272e4b0896715560b841c449c585c202d41d7834e8a0f181428349c38bf62d142ff49bd8a5e17ea3dfc7cf0f7d103e557848d081d0cce220833288d72abc529846a936b314405049af855a20924cec5bb0cf214ac3ba4905954a27b418788d907c50c565558905062924de5558083126e1284482cb17062d23ce0d5819a91d325744b28aba915b2aac51e88f290470a1448386828cff2aac474867e901f16d453d86348d4b) (q (ReplayFast.packedGroup 6 0x28845a4450f92c2143c4fa4b1f814209ea588ce0f161f389456e44c785da131a57cc52f0faa113a579cdef0b392b6e68c8d2109fa2dba56ace671cf519b62aa866c8b3b16742e885749397346426e85b31626266a471c5ad11c516466a18d450b222c3a2a6c3af0a991a66291869889e3021c03584f091fb255c4e545a5907a169456a46d1878605fc47e42938da20a4a36ecadb05251b4e36886d288f72b6c369426388f6098a121c47b0485023e04786dc95d3023c7294add811e394210ac215163d297e6b48adc945b33e451644bb94be12ec5534629872e18a21e6c17b07992b861538ae095972bcc5564ac395d22aba554c17b15f1267633e8aa8928f110456548bd95862ab2411c0870112208a383c1750e0d16e645e85b890f7157c43d4049907a2672022c04900890b8e4a38aa485230b8c1484a9f953e2c422f6c6e10b322d7a26fc5ed09bd2d7e7268e671cf61aac5af488f954a25f4297888f0a7a2e6e27682e89733194c4fc4b2396463c0a4fccaa70b0a27e25cbc48f08f1266e4cd84de972b02040554b47968e3c024e4c9c91e052e4e379879e970735342cf4a9f97062a7a5c8c6df151721cc2cc8e0f0a171c6c71286bd011e2a2a12ec0970a1507760ee825c971f00844e040a3814606125c6c48d08fd2e2e08a89b8902f1c6c40b4b8986ca13f22f6c59b06a217b2150c529097907462c782a103a12e1e5538a5d0b0a1f5432a868a970b169c3e58b6897071cf46a644f58afe13d25c0c809112221ba5bfc76308c6066a23bca5f14a62abc17b847696fb030405486148e7b17e469745899e023c0c2998427084a162202ecaaf05ee2c1439e819300b92dee557818f08ed240e4818ed91dc12de614b8ef88e6f385c70c88a50e6d2dd640d893e938714944e14b21938e23e205dc0bb0ba9275e4eb8b2096e7382c2ba47938b8202d43c94b6f96220d446a6451b9c06174428d4b0b96162aba597caaf095e2cba5b6cd6715b92da637987a70f311bde67b8a2c8b73158c2dc45759c422c822abc5750aad18a6041862884e3061c0c4817284a7094c13845b98dee16e22b6c9610ad92d1e5a38f0296bf291c73b8b5e940b389436f808f0b32394438d8e6514092d9e1b28d2296c73144495828e96bf07541844b5d8f9e290a5acc3650b290d8e7368e6f06d20d8a300c5790c010f3625983cc9273024c309436392720d8a5abce21164239325aac84110fd0836106800511452d4e72c8d3b0c92359c56e88731a6e353436c8e0f1ac6389412e808f1bee1b7428dce0b0a352c466918b10940b281435e4b119a5a288469b8b10969b39844cc4b499ac60972517cc3d18a224ac2cd43cd879a21e243fc87f145d205e40b86bc968f10942138198868b20841a2456d85d215b254eca9d15492d160c28b438b0213d25a0c1ed03092cfe1ce84cc8d530e7455c46a78d4e1aa2499c3ab12652cf655782ed15d1080e6a182031a892c7629880329293205444244f1889613c230dc949163a186a3d7c97d0b0a17f2267c7af099d2046072866a8a27144c303869a90072044401462584622a940cd85230c490aee17b82ba92ff141c34d48e38e12238a2eccaa30d9a144c28f40bb817617624a4c96712a60e0a471c5831291186e4b3895307090746130861b03a1195e4bf865691c323844714b37812e238a234c469129927a67368e6f06d227a42644b338ac213c2300c09b0132141c3008b3b11c108366a1820d1a89142e283850b0a462d1c3004b318c9a066a597c2f704452cb605480c10d311fb655782ed0fd915b63fe85150ad92cae0d4819a96530b841554b27846e0e024c2c2fb1176261258dcb1b03352c8e4e489cf15752c264448b3b11192b5629587b090f71bdc2784737913e066a39ac7370e6a26da0e8c47b03a221ea359c6b303a12a56010850692530bdc46a430986122b520fdca95061207ea352c3090d49240e18489028a372a54184851a923b2c24494891c8d7b0c2435e46a9952a1aa20eec9291612077236eca950db9076e54a81da8b3724a4584859a89bb24a458484dc933724a4584899a84eb24a4584827484d724a413540a1925202821b2cb0906c90a3e5848929051d1afe58486be80172c240058d151a5511ee184847a83a30c240e84b21952a38da58fcb091a2128b65848d0c811f2a5471d4073811e01cc5164b1b902a1d9c59d888896331f2c2838339867217f258bc81f13812bee557848115f611e21aec5d506ba17041c04b158b4e141c2ef480b8e96202a122c5a712fa1fc4471422196122a5449482210d5228a41224b1386a234b2588cd4f1a3216522a2c52f09da1512587c2091571167e2cf825c95a703945584a7589da2b4a532caaf11762992514ca291c050c261848f5514be3d5a184c309154d178669e85e08ea71d4c53a809e8947123455784a509462ddc3214b0d8bb22cd42ee4751955e196432e84fa84071d441018aa6841b084410681989617060c3624b099a0605f4682476d954e34bc69d876c8e1b2abc24682ed08f105f6386817d154d2c1e05a839b07052c1655782f7096611da207caaf05da103a572c70d0d8911de5578ae508ed2c0e07f81ea9603132c0dd4aff88b62a6257ec7cf0f2d2be62598ae695ef14242364af58c4e10b20a0c52f0281211e5018ef8908b211442381848b6717b426f450d8b66) (ReplayFast.packedGroup 6 0x5721b9c01d0036057202ec05d15590d1604f831e80bb0b0415f805d05820afc27b82c1057e0d14552837300262f1a1b9c37f107e1abc0498a7b12f216fc4c8858b15550d161bf883f155a0afc160837310ca0d1453d852f12f216fc290899115560ddc0d0858b0d5d0dde53d899d0aed0d1655682c106e60ae41bb837b107e2abc4ea84b309de024c4bc87f7068a24fa1b9caad05820afc1b9805c8b5f1abc2aec0930b150dce2df837314f6262c4c48aa30ce614242368bc286e70dcc1bd85af11a2212c40d855d104600e4023808507c22a8a2d7ca7b1846234c5dc85ae984720fc53d895709692ee641f8bb908d930862d086428aef0e8456b45598ab215da56dcaaf089611aa565caad078e1d9248dcaad08822b2a320c641155d22a656d8aae90c31904557485d907e30320dfc8a9037d1bf63bb86fc8ddf246c4b781ae8af7141c60541e7912e151a079c09b0af5028e07980a2807b1bbc28f402f807a00bc0f3481390c20ba442e80de8bff204c1f1457b8a0e066c2bd85fe983f17a458641318d5e134a097c12f026221b260eca19016e02e43de86270e71306e551863d124530663f9819a966b2cd44364bad84662eb260bc08106b20c6a60aca7b0dfe27f437e4c13955a11041e2842c94b7296c0b9497b8f9627ac4bd4b7b94f62a0a09fcaaf05ee2dea09ac135027e2212608caa7105a1bcc3ab4c0f9e163be45018a470a6a39ea606c4450859302e34d85dd0bae02144b38316981305d40728730980f169c31a492791d221aa48fc91f124e2aea602c9570fe518de33b863685931c541644c03953e2d22600c23f041206da5ffc08501060f820a9c0cb136e054c5fec9e515752fee07f81d885fb1f3417e468b954e1f2c34545af8f5216ba5fcc83b13212fde41d8ab294032aac50083188c9334843b68d3d0c912fd62d58380953f26d41518ce30dee348c1478a9f03b92fce7858b138b1e2c4a5f8caa30ce608ba23ccaaf091e0efc23c4521812a14825f7caa70f961f8a06dc0d501b625a228dce031466146a06bc0d70ead2fb649888f897d7025c28a8b1497d31c145e3473d89ba1cf24cdcd2f13352c8e5918f0097cf25f42bd890e97cb0f2c1e2865a97c725841da4be1955a0ef436886af0ff12f7e2db87b8978f189c5e347558eaa1ab25eecaad077a116421946a79bde1a9a589c6bb0d66090a2bbc5770a390a9600682a502cb01ec333415d99da33bc551862b154a05940ae48af955e1c2c4574adb8e16193a55fc7e1072e0b841c14365955e294455f41dd936a0a8c67186f704f60d9456d8d1909ba0774589859e97b7170405a846497ab0ae45ea4bd98b7e2e4a5ebc777113d174e4b085190ba52f56413845f164a10ba3ddc5670bbd12763e787ba849310fc124849c89830bc453e406387da018c260472d8c7e1cb231bc98b0c6d2e4e3e58b9297a71f2c3858a8497a305ec6964a5783b61b7a451c7cb17a1195e52b86568f5b0f6c45142d989960b6454c465d8f5a19725e8c7090f712f3e3f08382979b226c550819a900f09444034bcb91621b1a450c9b51141071e51e81c6951f2b1c28c8a070ace043428f8139151d10d6222843492ff169c3d5810d12fd016e07c82e300b605224bfc7ab12fd0c4e55786ff14f60c4a5e4caaf0dfe28f43204031899600c40cc40dd82ee03725e3c17309ee03725e2c9610a32121a5e1c7ab17852a163d58a849787263c3ca415d82ba06624afc7d304aa2f0232ec95f14e228e432e405180a206c25e0c7ab0b4e11925a2c56b07c1092e15a8b44841f1e94125420b841e082c0cc4bbf9e2a163a018c07d00612ef62568ab886db05ec259836c856f061c0c482b68dfb1e9437e8794943f34844e4ca1f1691228614d86f7114228b2113c7cb044d2296178881c8cdb061c07c881083e707cc33646478c8e18e2451c45f08791bb64e48f008cdb03ac2604273875e0e2a0acc15902be0662062c6ed0822030406282730cd9227e37f87a5113d212e4c4884a8c83190c5bb8640913f1e545a7879a8daf380c36d86d71c2e38644528e0f113e21cc4518bbb9a9a297a5dcc7a90a592e665538a5d17312c464398b10823b081408e451b9c1e146a5dbc12d03092ed628a86070bad146e72c851a8a1f16c42874ba9936a2ea23abc757154d2ece2c2868e97631f2c4704baf87220eac1c34b9f90762a9c3798b9e975b218c1154a65955e29ec532408f9c4a023a4e5c5b30bf2272a132c44b01e609925d5c9cb0b3617e42d9451b9bde17446fb8e25011e146a5d4c29b0ded045e2e381170d2d1a9e70185d10d4d045e06c8116967f123c0c18478822f26fc09b811703352bd648082af015e02cc57a4543857e0f1c216426d92c209b224ec49d167d099e2bc854284c7098c1334ba794f612d22a4c3910a912c5e1748b16944f1f3c41d85bf12f2289c2978b9a974b20fc2164ba3954e1bcc38f87569743241c41b45f78afe17da3fbc97d0fed1cf62cf873d03b914b62968a9284bb023412e4b9f92f21f2c3b18b9c896b16fc25a4b9d85d21d9c29282f2853b39dc14e4a75954a1f3c4bc8a7485432a943e782a096df28cc7074b178a4e222252ccb17154925ee53c897b14b12c5e3d481850a5a1f240ef472d8de6202c396428994a22c5a121c24305112d7e37f87a7101d2cb637987c90f392886596819a93eb))) (q (q (ReplayFast.packedGroup 6 0x1464092806501922c344b2895d025a1c3425389ef181a008c38b83f7043e292455580b900ca259c3868aad04120ab45778aab0f7a307413f83250639008e30286071546012428c87ab05e20d740c2846d0856182455187ab0cee00b432380230a0d110e08684c287ef1274552435d90361414261420998121d045fd88108193128404285cd03662b4c1fb82ad181501965248aab024a12845108aa3016a14643d580b9155a10b421f84a700be303410f82190886121c0428285037606cc56980ef18561ef4156865f154a000418b83190efe1e1422e8777071a01940648a99177208243ab412595462884024812d016a14643d58a491556087c38684a713de30342e086ff093a2a943fc84bd024a303425e8a491556087c386812d1546012437f849d154a1fe417085190f56129c4f78aad06ba043408881050efe139412c8821181230721aec55b0efe2924555821f0e1a2a8c09686ff093a2a9425389ef155a2bbc34580e50dfe0d72345c96715561ef460e827f064a0c722adc0b5154604b45248aab043e1c3437f849d154a012428c87ab094e27bc6068aad0b822e4c3cf865f154e03bc3988c310f7a307457780011042260c0c283e30abe307a092c443090e138c2af8111020a04940c244bd954619dc60d42a185e20dea096ca21154602d428c87ab14922aac10f84a713de303455685c10f1e1e0c32f810d01de30c41508c1b09c62bbc25e87f90f1e30341508c1b154604b4024821f1492129c4f78aab0e1a2d943d58519021a197c0778c310f0629dc5388aad0b822bbc4ae898306ba02d43de8c1d000220840c283e30abe113458687b3059a141c5088a17171d12f6552852f059e12f441080ff0cd63072271c0490a321eac3f38443176a157c261818486bb19ac3a280ff008a1d8c0ec8ba085432a8c10f8a49094e27bc05a8aab0e1a1e3c3d58519181a043432f80ef18621e0c53b8a71155a170410c8ab1010a1754586896715de2574304850705421fe401180ff10221ef460e827f064a0c72150c9ef043e2a9429782cf097a208407f8811183904b610f8a49094e2a8c05a8aab0e1a2d943c78a7b0f561464606865f01de30c428f8a7714e22ab4216843f00be170410c87e908b609a455286cf0d961d843c780b515461eac60687e9154a17641a0821f1492129c4f78aab0e1a1464086865f01de1e0c55685c118360d745088a1709c619ac07f82a1025a04dc43f81850a0e156c58644e3816e02e4146435d8f1e303405a8aa30f56146428f87e9154a1b3c10f8a49094e27bc05c8aab0e1a2d9432f8c310f0629c405b8aad051a03bc28c87ab0e1a19ac07f82a1081a0ebc47e835d0c5e138c2af872708921a2c1788a0b0cb51d8655884a1010a06e42ea8b0d153223a42248aa70ec2164a618c2e115553056553875b0f890f3617b83cc949302d4556842d181a1104143caa30f5614645f18961178a0d7c4048777114909e613c82869443292455640e3946a038a07dc0e501f5082e29e8a20840f0614483852c840b082c103820b040a2ee2103cbb9040e0662560c8d111a61ddc60a40f781fe03dc0b9819f0eee0614178832284070aa456041ff840607fa617c3bd0c412fce77c871d17e52d6e5ad8662829f220c0a7888a9263260c4bc8386874b0e94555422792fa089a071c0e309d224c40cd42db895e0b6a616c69701b2171a615c0ef07dd1c96176872483d705d40f54b4b8c4e1d92565c7eb0f6e15ac5a585d28ed3240456587e083ff17e43b48aa7000607fc0cc4c29894a12842478aab11762182035c06b07f21dd2613caa50a461b341634c258ec6118c1128b1a98472a9c5cf87cb08c52cae40f89b89457226c595815c8e8330243a044cd8e1628aa11dc23b0999305e4bc883b15ad303e22289ef0865300e06182e897d72a944c185bb0b6e14bc4824bc38d5e10ea583c2af160d2ef641f83e49773115422e8ab8975b225c17947038caa2f2a35ece4d1cce1c0c2cc871b181e1af2374c6e90a8d2d8655582e10c6d0dee528837b16c2193a343c63f0dce1a1a48cc2e1069d170e53d88c90b86255c48c4b9784fe2f1a3bac6790ee92e560488b9496a705d40f94b439db22d4a585caaf078a2c2a59ac61716452cbe3e484f2962f2f5455643d5955a0f5421e47738ee6204257acaa50a5e27b41874a9f8e5e0864232442b93d610aa547c97917f1260655783d1165d24462af8b0c885726042154871954a11644884421966a21c20fbc1f7084113561d884d4884310841ba44a989522ef248ec91d154527565cb8aae8f6320f43d8487586a221d4553499d8b4e159c4b0860512ff14643d585de927f0ba4179469f8cce1a7c55386530f9617223ecc1850a521f62167c983059e0f8a471c2150436330a45cca8f1545031637480c48e7b02d45d641dd8e7a0772452c97f1545212e57a8aac84eb09d454f44c180da13023d6c27518051d560468bea80b7016c55246a3811a2c5a336c087114915760bc855c8c6f305c555416982d21d521f4c7150c6d0a960c482a480c70fa4031465d8f5a2ab224ec5a709390db61b68aae87af0f5c336452d8cfa14b2263c4c7155d09b61368aaa8a87150c556448989122aba164c67b059119164ed865c81bb0f2406e458b9182212a2bbc8b911c5148645c8b4286ff259c351437b8c8a2aba00cc019002e) (ReplayFast.packedGroup 6 0xfc00982c115560ab41de883f05720ba44cb82f30a4a2e740cd8b6b077601ec02d8aab098a0d6c34082850069016e4b38946806b2aac03d8034807f20fc15c82e905e614ac41f82b9133e2a9435780f9058200fc0be8772807f26c441f82af077a303c174842115461464157883f0572267c55283bd1362303c174886b12ce1ff45558285077610fc22c82f30a621abc07c814900c20b8c02d81a11356269c0e682af107e0ae44cf8aa5077a26c460782e910d6259c3fe8aab050a0eec22c82f30a621abc07c814900c226b402d82e3034226ac4d381cf0afe06142618123000602b451582e1007d073e555843f0fa60b842e381cf04be1dc404f83f5063d0736553825f167a1494261818505c20d1446780e5013e1dc418f81cd092a0d2c521c3ab11690d165558a2b068900fe551803f0f56106c33180ef07fd28ae252848d091126c641f82b9173919965ad8664935726ac4d8888c90df0c6c18c8967050a21ba4d3c9a7134622324cfc2e905e627b42938766932f267c4cb888c943315941f04313955e0c4c5bb8a64942f0bc45574291857e0a4247dc7150f9e2a122edc8fb0bb51d6e3ad81f9154d24be736892f1cdd154e17285528caf27ac3e88a790cad28565018bf286db123c1b649f990c601ba4f8ca55176519be252866e92df2a9466c862b0e69249e3248b6c922f245c5f3491f96ba2a92168c53105a20f8a022c0451cd91b661cb8bce8dab1b5436c8a291c1d24366a88bd11a75231e4bc881b108a220a356c9ed1501180e4c1897905ee1d1213dc9b504f505a62c2897d0c0500a644a889302d200a43564823801e0054138480b8976088a3f3c2bf058209c2209c4bb08251ece43986db1c1e076c50247859732231a3b0c55f07f51d6668c818302f634846ac8aa71a5a34dc5a4820d1a991d1635785c48e830284544473599c61bda2fbca8d0bee0612398cb6d03063562395c40d03be2c0a38fcaab172e011a333c0790ccd1b9e083811501951b4615c8aac8a03141c28046c9849e095c55c46c590762e9a35cc431121a206435881848cd71f3c27942bb955e1cec15d465f9a763542310ce030ba22dca268caaf05ca13422fec6731795179e3bb8bd28bbf2a8451543d387a60de22d1c08b0b4517362b585de8b47023459b459f8a6a2aaa2cdc5070829019615c80648afb1c2c32c455b91d22ed22a9c4af1429078e25d80ff03c60762282c2bb155d11de2928bac86f70dec55744158f4e0fda209c0ff03c627e2058c0b111190de65568457057210f21b2c19b101615f43a34269954e1f2c2c2810884332a8c28c866284131f2c36441b98dce2a8a0d9c60b12de17f20a2c53113de1ae40a2415587960d9208dc7cf04b903b62cd83510b3d011648f8e6e8047008c55683c707921ef2012caa50a5e29d2011c023107e087c01287890f1e1e0c3bc85a503722ab41578a1915461464072842b0cd603fc0d989ed13ca303c552810d0a3e104c3988045154e0764616869701da0ba408d8155124d06ce33580ff0342054c2098731008a2a9c0ec81b28373008c1bc821f13a906ce2e3869705e209a40c2415394862a92012c02306f2087c4ea80250046087c2e08aa300922ab450c81a101ca19ac07f8153088a303c310841503661bfc3df8aa50e6201140ec8bb68367087c0118aa3155a28642e080b5004a03943358153088a188420a89db13b2303c07f80490342252c55587ab04322b4c2828085093a2c34552844904122eda0a9c21f00462a8c5568a190b8202d401280e50cd603fc02481a112962aac15785190f5620fc10c81b30cd603fc02481a10dfe1efc5528731008a2a9c0ec8153030a154c091842083672b4c28284a1010a12740dc8b0d154a1814303873104122a9c0a981850eb6130a012c02308ee00940d9447785722ab21e6c9891036208a0a9caa70f9611dc34b4025816a008c1bc8701016e009410f85c10d8a168c40880ff02a61cac38f855b10c22a941e68741154e1f2c34b41538f4e2c34304860b02a5168e01180b70d5e2ab20a9caa3102203fc0d0842b11ba12740248965154a082460486d10e8206141788aa71036054c4f841b3816a02dc011821f0b82086436285050366087c36285a30f562a8a2d1c4a10a0a02d4011883f043e170410c855b154a168c40880e518121d0456980ff03722a9c04287cb0c022c342e38c150bce178c49f41b395561a2c0d980e50b9906ce0d980850cbe1eac551468b894a123c430465f958e2a8a2e6c6af1559168e05b86af1559156e24e8aa28a0b02dc0118025043e1dec3c2870b155a2a9c15f8a19178e204455280ff13da290a221c6470ecd0fde2b28b0c877727bc21943ad971a2aba18ec9210d010c1624682da85b3157c2ea426990361cd2096c48d05ca12cc2414125954e1c2c4fc40c98506168a032c3af11f9017e55582e10eb1008e5248aab043e170410c8aad094e10b4606805f087e2a8c05c80b7016a1c343d58519025a008c3f4845b154a12743398a67149a1bfc08680ef154e2ac4250808517fe06e42ea8b0d1532259c306850704d20eb4002830505b20eea011c12d14422a8c05a85190f562924555821f0e1a02dc05c8c0d085a170410c8049024a01940648b0d0c0e18140118be1154a1274339844308d9008e55180b50f5628842e08219043e2924555842d0172)) (q (ReplayFast.packedGroup 6 0x2aac002880904da02b20dac6730a3216a45558951036a1f4c3a141b58462189428387ba815b05d41198b0080cf2aac4a88aa5033a1eac2d48ac70ed61f3c2b08067154a162c3384067846218940da80ad00ce28e453789db101906d61fc88030309031e06383c707921ef415c843b0b7e04fc53d8009151e2aaa063c0c712ce02143d5851907f5018e15c8453094d00260df8571001224e4250817510860b8401883af05720f2431387bd003e0f741c587ab0b52259c1ca838d0a32281c2ea860d010a07d4217845b08a62a640da81b701d6298c1868062837f00c42454063833212ac0fb400990860b842b8813f075e0ae43db81bf07960ef41e487bd15c20f741c589670a32018c313819d0b5225ac503855f03a614640e184ff09c20e841fc818511fe141c325800913b2271c434812109c9074e45e8aa4837f00c415c842c8013192c22489bf0012273447c4067948a292c28c85a90a02281c304860b089212fc01089d9037d018e535808507f500c60118bd502ea0ebc15c8541154a13841ee838512ce110422287cf00c600c403341bd954a1f3c339862480cf2aac2b38aa30a322a943398231114a2024174886680c70ebc15c854115461eac28c838512ce0fec018c2b90a8224cc1d7838105f2235c551843f08721d0c031824f04ae1b243d2803080c70ae42a08933075e0e0455284e107ba2aac17c82fb070a259c46b854d154610fc21c8445164a04fc3a182330f9e19cc12782570d922a64255849700c614440188a3d00ce02142b481bd0c4a0fb440483670cfd019e4b38aab154628f456c8b7705660a142b9822e80c72aac55186450ce60fbc28f81d30d961b3c51e8bc90e52139c159896914ee0a14311822e8063125c2558439087e2a641198b5300ce018c072837502e60d8400f80308a830ae445c895912a2150413948b9954611141d782b902ea2e3428c8aff15462e3428c87ab171e2f5409f8a7b15462e342208445027e2a943d585a9154619cc46383f911712bfe55582e109420e2c3d5838d07f6021445e8aa507de1ca421f8439088a2c94615843d15fe06d25c7c56107f52e3609f8843155622b209fcaaf096604fa5bbc96712d613fc5558a3d130d2a5e0c78a0a945b2ab435783e48def2abc0bd870885370a6c37b8a2d152e09ea5b9c2330f4100f628b803c96d72e2456f891d06a22cca5aec397008d2d6e66180a092070a5c481437b88620dea4b5c39712ce237232cc96b129e253227dc5a109f619625a8ccc30b292d263d584f285c70b94257827105c52cde43f876c919725cc465890e966734b45ac4af58a32255c4354aef8b7e04f2033cab91532019a574caa71a5e0d4469b8bba95c709c438440258b7e0092050c0a10dee28b454b8b1e95bb2a8c661862b17512b263818cc2924f1afc4934abd90de21fc3608a7915792a7e437887f0d821db455e4a5f9c4e2b7252cce2715d128ce7128ae88dab28cc36a4a0194663842439c8730da926d66a78a5e923b353c5a448e391c6349247dc8e31a4d002e471800a842b0854692487f842a349a437c215001513f648e84fc8b2b24742ca4703923a348a14dc9b505350a8e4da82a28143028414d4275875e2faa0b8c6730e0505ae500886e81db09d4076415782d6055c0b8840b107620ca37dc3cb10fd073637d81cc918f19dc47d42a185422aba044c089118d1f6654687d883bb09d40ee4a4f94f6293a120c98b048127162208a5890870ae44e24345868a2ab207dc17701f50c1617283048407080c55641f7892e07da384c843155d01ae036806a8d47022c351466d80e219b2168c9ef05a1018646180608d6315fc38486b0907b170454f42cf93de0b3a296c83d0a59082e276820a922b20ec48a49f38b6227ca511c3070309233e4678a22924f1b044934abd96da1b72493c9270db92ac65538d2f06a21b0a544c0a1054529e65538d2d0bf2197a260c6f300ea19dc31e84c094eb238c68c800b1a4a1b02332c6651545299e252848f0911272e552867b154a1f3c57a499b918623045518777143a2f4c5538aa91559137626e899a9363380c70589d68cc31984551487f877a21fc1b742a580260a92016c9b1005921fe085828884831944120468988162aec4f2888c815b2a9418786510d1202b443f420f8ce62a8a077c0ef041d266e4e5899a85af0abc16b4a6585ee23524ffc5170d02066a037c5c900dd1f164ff8aaa81c30354070868e81af1f1401480d694b31114564848693ff0d544ff49e190662a8a436c86d10d60a144f0470393da1f243814a4991362a8441a4a2b954a27b452c49b1888a10b24d5c58b0309269e3e982550f711f1617480290f891ab63568aa4932f2abc45b8a55091122b62df8a7b151d220e1d784da8cdb0224218866c8687008c2e08464845f2a8c45886730f4a08bc0cd85170686147c077844507f91e6e72c85028ee7025c04587c90caa17f23b8c2f705b51d8e3cd8b510f3902c605888828e232abc2e3c5a71249125628c80de87eb2a9c37987cb0ec507d60fa835917290d2e577862e868b1164617431f81062ac211ec013001a0ab411e42bb802a003c0098aaf09de0aea171c49307a2120a0e7c019154208320e6c67b1579048e55588b7115903e601d8bd5154901863888b3280b72974571403f907e0ae415783bd007e2e74607856c807f) (ReplayFast.packedGroup 6 0x187e400866c8c2f27bc22f888c85871bfc55741eb954e28f437f856b0f4e06143bb863d064611944af82c301fe07aa1bacd2f06ea2a9a2fac703198517ce14d8d2f154e0fbc2ad45ed98a2028449585cd95122cdc661870315d116be59b8a9f16da1eca051caa7006a294c05186968ad32d9c574456782521bfc3798aa702fa2c122adcd3706cd0dee55782f109820dea2a6cb6f1409150614282830841147e2ba8a58821f2abc52884310c9e0f2c5518519021e111460685430582122c1508aa7033e2f1a280c687154513ce3d38a7114762032273c95d112621aa251c967072e0802087caa30c7e041408886630372043c0a389ef165507de2da81f688a70c1c48341c7955622dc0e341f794f607da200c5c100461e52022c0450c750b4e5b782d280cf37dc03343ef92561c0a1bacb6706e90d565b38b88808b1b9402242cd9dda39147018e0b0aea110c2f68f011e061a9c4e989d10b1a2eaa033ca0100cd04a60948401169e17a45518519048e2aac1708aad0f962a9c5618a711c8a1e9c76c86b719b631446618a8916b62cdc3c18d5916da2a7c69785f312561f043e88f151d061f4c2988347117a3bb470185250a56174436d845303b60b347a083ef187a18bc586896711ca0d641aa815d0f5a137c5b78df913622c3c22143ef917a380c55585351c8a3c545568e83069637bc5758b0f0dc2166440b8a03148e39ec7328e59017a0b0415f8be8817b2aac17085c5104a0cac05e892c859b0b845618aa3078a125c50e81e1006a0b341aec4bd03090d2e55684411095091e4b08246862b3c0478186ed0a66273c2ad412988022d3c2f487cb154e2ab435b87d30a620d1c2798aa3062a3d046288cc30a322aac1708ac300162a245ad88fb0d822cdc3e087d10f4e22f4292852b069614641708aad0f4e0abc220884b0506139c3ee862f04da302c011885110be2f5c251812916110d2e6f786d306960d7415f82c10f962fa4553435d8c5e09b420a896512ba0bc427d89d913ca12f41ae8184869722f42e88aab05c22a9c29a8a89166e34bc4958f151d061e9c2808c3d0c5e0d2c586870312ce134c4728ae91a6e0cac1a883ee8a032aac1708aad072e209405780b30e3d0c5655582e1155a2b0c1e28a97091a04b424b88bd006a06445eb855f04da25ac36c882504fe02f418a44f38ad625844bf8aa289cf139c5948aaa89cf0abc480861b0c651366557894b17910b6628c82d90df912ae35784a688a73c0478186ed08a6273c47444978fae04b2245caaf06f6233c178447185e214da200c83b0801110e5558e450d7910064ab8401155e29ec2da8aad154617a43e585f515ae25fc553805d1582234c2b280090efe129c292852b07da27bc178844288d31144234440188021f2c55385f5155a2aac1728ac30f962a9c55185b514f62b5c54b8ac088b70804607876688a72c8c29985650c3225fa200c9530ad62a8c2da85e912fd0fe617d894d14f60bdc55740a78152029c12343ef9cb239146f7887303b61b7c7018aeb161e399473d8a47053e240c0ea879b0aea382c6fb8adf004635621f6c95707421b121b6c36d155d07de46481f6873b2b8c557439585ee0e221c8c7cf13790e3630b85330c3e2c8a169cb0f05a6297a1c2c351143d0dd669b836786a22b7a1b0ce650dc239ec2cc8a4714290b9e68c8b6a856717c472c8e60838f071c555426d8f4e244212bca791a321922127caad05721972123c7a70b9908be01185c109e5085e17284d8841729ec57741d3898a259c51f41bf87ae1abc1f241b796ba2aaa06bcaa30f4a2fc2023c44517b900d601a858b15562a5c55380350b162aac17683c5091a000441c881b01ae2c240e984830976303c5788aa30b4e008c3d587cb154e1c2c41c8519084221ac275880106fe2ec201ac8391036035c5848af113ca2a8c2c58aab091a0bb41e289890002169c01a800f181e06dc1428801037e206c1e288390b162aac55180d7161200d400781b7050a0bb41cb8046837f14643d5886b18162594283844904e204140888305137506de4c480010d0628740db8aa70e7604b201ac3c5037e2bc441c83c5006a303c21040358a32162c55582ed10720f14142820b12ce00d2105cc0f10d506fe357897681af2a8c55480d7154e060c44888970b162aac038870b0f96082c0df8aa68417066c182825881af2aa4215858b15560bb441c898910362a9c52981b70e161f2c50e8a7101ae1a0c1e6885516ba18ba100c495080107de4ab891483d316bc1ee41d388ea091c1608976837f15e404d80990b4e2c620dec7cd16d106de2d38924836b294c23840578dfe1f92028c05700a1059622c8ad0818f241c41b40ad8a5e082c4de4093853625bc6624067961e297c031ca291c1500c604982e702c900260048aa2803f0244255820103d10026018848b078e0f243de82b9018e0024555806717aa2a942708967027e26141e280ad02ea018c0048aab078e0f243de80c714d6189c0338bd5057204fc1e28985003e2a9427087cf0ce602b40ba80051602132c10b852f0e55018e0de81b5073a0e443a1823304ae06ec0318a98836b169c3b540ad955628f45e48791154a1f3c339823112ce2aac2b582b30a0e25fa033c8bd027e00241e383c90f7a2aac15c8985018e29ac313801f08762a9427083cb077a019c55287ab036a))))) (q (q (q (ReplayFast.packedGroup 6 0x13120d2c5d1161d059e661829a829b2a6c0ae413b90fe243439841318e9a099a08ac6570b7e2a9c3c287cb0b0a297448a8c2312aa253c4f28c10821f11e41eb83010d5e0f9207bc08d013a1cb205ec01f155a0f943da84af15cd007e2d3801e814f2abc5288ac4805720fc41c8907085a1ddc31e84451245007e00f802b155e162c29580bd154500ae00f80f70ace2ab457883c515462a9c3798961014e15ac3d3897f0056178c27c40f7803e03dc5548aac81ef2abc2c5852b154602f637f801f12c215ac2b3897f0bc6152c1788185098207aa015c9610a32267458a8835101227145d2401f8b4e14bc66d800b1986086c55582e10f4e159c0d28aaf0dfe14ac551859b003e2ab41cb8c51014221fc3608b1f11aa380c7418b3b1e2a17447a085351c8a3bb444c834b1bde00ac556801f15560e5c17080bd015e02cc38f40bd8f4e159c55681a5155e1bfc2958aa30b36007c55582e1104a0afc1608be880572a9c69688c507ea29e42fc8bb113c61b4c00286db02ba076c5b38d3717762bac58786e100560fd437f88c505d22a9c2608a530f4e14ac2cd8e830a4a20fc1608c2502763b643138599033e142c0c2861f1cb100ae05e80551ab22d0a00fc1a5155e1e9c2b38b3b003e008c6ac8525068614bc66d852b1e823bb476c8e450ba22aac3d386ff154622f47018cc3043630f414d887f1256314438185e100161b045b682930db6076c33b82730b363a0c28c8f150a6a03dc7018c3d1d06146449582e11e2a2ab42e885350f4e1d942208393055e0e243ee802b04360a6c43f87030bc2002c3608b6d05261b6c0ed889b0df61eb472c854c805718cc0158b9c81ef37bc5758b0f0dc2110c2cc8575102e382c5018df7148e17cc3d68e7b0c0233bc44d8e650d0a39642618a228057031c4288760803f06945578525154609cc3d385670dfe14ac2cd8e830a32330c2978cdb12562ab455582e11e2a3d0477683bb0556380c6f784531c8a17445558aad0f4e159c0d28aaf0dfe14ac551859b0776380c2978cdb0016330c10d8c3d053621fc36082e1055637bc4958c510e06178436986db03b614941398e8316763c547a08eed0a6200ac07b8aa30cee24ac6618c3d053631443818aad15560b841558def0776380c1398e830a322abc21586ff0a6a391477687a704aa1e3c76c810f022a0ec41d5878f04aa2a8c33b8e450ba2336c0058cc3043630f414d887f0d8237bc4958c510e06178436986db03b609cc78a8aaf0dfe3d0455585350f4e043c00f8aa30cee24ac6618c3d053631443818b6319de00641b987a1035a1a144a0896709c5007e319819b000a007c2fc848b177639645c8401f9c8a002c10d829b10fe1b0438185e10da61b6c0ed8d2f15d22bac58784430aea382c6fb80ed19da33bc0ae87a102ea059c00f8a40822b18cc1ee8387107e259c251845b08a20ecc4ed83cb07cd03de6ac8b6d15d62c3c07b8aa30cee24ac6618c3d05c21eb4677889b0d0a03742ae813109c503de6fb8e0b0aea3b64221402b9c8a17445558aad0f4e159c0d28aaf0dfe14ac551859b0776380c2978cdb0016330c10d8c3d053621fc36082e1055637bc4958c510e06178436986db03b614941398e831e2a3d0429a8eed0f3e1e744af8ed903d206945578aa312be1464297852b0f4e2ab455582e10a62140431f810d00560fbc0a68661088a0fa408a854309ca206c0c280f70abe0b0426988dc83d318cc0cd800503d218cc292819b102a0ba40d28aaf14e21e9c2b38aad0dfe14ac2cd8aab05c20aac1dd85190856294c26084cf0a5e2cec298896712ba134c01b888d0c2e27940a28631105a03fc357874714d6021422644cf87f6157c31141e99a5e2ba45758b0f0dc2110c2cc8575102e382c5018df7148e03b473d801901ba05d42678e65114e07a2229caa71a5a23141fa85f90982066c17480051db22aac29a8e450ba2002c10d8c3d053621fc3608c510e06178436986db03b634dc5dd8aeb161e1b8417084430b3215d440b8e0b140637dc5238b831cf612845178e6500320dcc0ae8e59061a0204229816a821f174466d800b1986086c14d887f0d82178436986db03b62a8c78a8aad1e822134087889b1cb22d8c36f8bbb1515188e483824d0309166e1f6867704710eee1d783ba88432a9c5298c2487cf2abc305860909f50eee15c83dc84e73c04781859b0a6506962d381a4835f0e5c3f082b904e506963388aa70de62aac17285670f4e2cec29283f5155a0f141dd8aad078a159c3388aa70de614941fa8b3b15560b9425d8463044a2dfc45e8af10cfe04ec3b3883f10ba12f455181af0c46008c2af88a310f625ac50e8389081e0c9c0d284c4877714fc4628a5303360ba445e8af10cfe04ec3b3883f10ba12f45518623035e21ec0118a1d0f3106be1f3882509c504ee59d852b154e27ac4f288810842303c1dd813b100212f44a381af030a25942bf8c108cff2a9c3798957107619fa341cc2d033519fe6118947077519c65568aab02f6282a2cdc9d113a6166a285ceed0e6e278c28544219102303c210466d954e2974231465d82fa1bfc38646338136166a1f7c53101fe1ad40a64107820e2e2a166c0a11c8a380c6f78aa70bf234b400586c308f61b6c0ed8ed91dda0fbc4fa8df700ce382c2ba84430a66278c55083690599188e483885d0979) (q (ReplayFast.packedGroup 6 0x14bc4838773084109b64d68420849f2e1455341fb9bde380c2e88b1083d702f455381af154507a655380bd004e2ab455187a5041607a448080b3015e2d2a0f4caad017a2a9c55181af155614d472c8e450f4a082c01382e111aa380c1fa86ff0f96231439b8d591bde17e46968c51151221bc361847b0db6076c36f839703d23d047418f151132330c050887f14f22db45758b0f1cca39ec523829f1db2142a0f4caad017a2a9c55187a50dfe1f2c01385a7124a1e7453d8a1d14ca00d43bb857f17461ac20d7c4c107ae01244d541ab93de117c61140bd955e0bdc5568aaf017a0f44257822282cf25445fb40bd817a2ab455783c50ec902f605e8aaf09662ab41e283b6817b059c5558027155e2ab417283c501ee0eb40d58aa70f961bcc556816715562abc07b84bb08c606bc1128979107602f417941af954e2a8c0138aaf155a1bcc3e589290f4a1d8c33c86770b7e1e640b38aab017a24a4172824f128606bc00085f682cf2a9c5518aad004e2abc3e583c502ce0bdc02481eb107e20e421685c5088a260c0f441eb955e2ab455386f30f960f1417b83f50e121ed4111842d09761114231856c83d3007c25e85f68357208c3f381eb157e0cdc39c416780922a9c3e586f30f4a16fc3b189510b7225e441d8677030a0fe44028833112e22444058b7e825f37dc3104119955e1f5c58240fd8a6214bc1a340f7955e0b9429f402f81422d9c58f863519b5009e0138aab15962a8a013c1fb059a2a8c013802f033e169c5568459077a0a441bc84a7060609b441f82c10c0e03f455681e90a32067c02382910abe1e9c2788a0d142203dc174819b025e2c245e389ad03b103f65e38aa6805f2a8c5658c3d03f604647418d59155a07a40178d59187a0a8c43782cd154600ec66d816710fe1b0408c8aad03f607a46f7847b19862b2c72283030a323c5429a892b0b4e3a0c3d38e590f96119445e8777008e380c01a85d10db63d040ed86df1db2166462885f50bc22db45758b0f1cca39ec5238a030d4a3b840ea85030c4237dc3d6889b1542130a017c5351cb23914151886f02ce21fc3608def08f62cdc5b6887303b61b7c5538cc3155a0ef478a8459094e22f424b8e031e8217445758c51161e17cc7328df71cf618845238503053e075414b86a51db23b82013c7a715460b3437f89f30b4e0c240438283155a07ec09e8aa700761ee43e9834710e2009c3e885670f2a0c0c565826d05b217ac4b28aad08b22a9c25c84d501fa1bfc17083bd068a10fc3a98295098a00bc20d841710420a2c1f1819913ca268c0d583e7007e1e2a184caa3059a2f5c55681fb08b21bfc2d387b90fa61e9c09e8aa70972135401d88710fa21ccc4f982e10a320d142208445087e13cc3a98295006a20e440d84e705e213ec44a89e516110a0e4b382d883f730f4151811903f60c242458aab18a2059c43f892b059a2a8c2fa85e110de1b046ac8b6d05260b842d38b7b0a6a391478a8a7114ee3bb474187a71cb21d9457882831e820fbc28c836102322ab40fd82af09162aac2d387a7059a2a8c17083930712260c00f87cb0982119433c84a70bee206c1674361954e34bc23483df1db20d821efcf01071a0f7c605448b95962a8a226c599089a17442ba430982320b340fd86ff0b4e1ccc3d38799027a2a9c1848aab0a6a39146ac8c3d0546059c59b8b6d153e1f44697830312563bb47418e59062a2bc47a08f15117a3b641b08c5108d3059c2fa855a86132b2c55141fb95462b2c55585351cb239146ac81fb187a0a8c0b38a9f1bde2cdc5b6887303b61b7c78a892b1a5e2a9c08c8e83155a22f470185d115d62c3c7328e7b148e0a7c62885f51a6e0d9c6fb86210a0607541848aa91e810db632585fc83f711a47a0836d155614d472285f91bde3bb416681191d0630f4151886f1ab23964551803b1256336c78a88bd1c06059c2e8887f0d8211ec36d81db0dbe330c62887030bc22db45758b0f1cca39ec523829f0612075428185751c1637dc2458ed903f5122e61e8f011e0627444e984250b1a177c3d64469859a169c55687a7154604f43e58a1d08ca22f443d80350eed06f653b81bc86db169c3f58aa2859b2ab44c082cd154e2ab455782f7078a0db2166caaf15e2169c00f87cb11ee1bcc3d38aad1e2a17e461e8c5102ce04645578f431d060a8c6ac88bd0ba22a8c3f58b2f1556336c59e840f198604ec16641198b6a1e9c2458aaf14f61bfc29c831315462b0443084a5147628dc2da83e112ae282428c883b010a04644c68468891722f4551848b099e29ec55682e50a7e12ec1e28701158620ec2da80bd12860bcc44b8891143228240cd81c90bca118a267cb451555122e551848b168a2aaa245caad117a2a8c1e285b50f4e19744fe895705b200d459e8b85154d053644d8aa102990c0e2d380990c65018e72c8062854f0ebc1538ace80c70c0c0318e6488f3396437a86df1cca14d4721806680c728cc0318a5886c31b540d281db06c1116e1b185ae88a70ba4479819a889b3bb472c8e4d060639845238a030612205c0ea8f011e0639dc4e9842713d1110e2af88d8834b380c5b781a487df18142b28b0c821722244e089b70216204a1f4c7cb0bed0f5e46184f4869737e470589d684e735143ad8d4284cf022c046873683d7136c057874483d30ef43b241ad8656) (ReplayFast.packedGroup 6 0x8c5b9406b955a009c02a819100560f241e380231546059437f83cb154e294c035816515462a9c260802b155a0f143d283cb14f622bc46988d113ba1ddc266406b83aa2afc26d82e1072e20fc21486af13060ec423b80790f9606bc5bf84c5112205043a983290396199c298821d028d0156556802b07920f1c592802700462a8c0b286ff0796007c02a800900d60b8402481e912d6259c042855f0c5e29ac35783810fba260c1f188151036141c0c287770c8d07a621d82c10d5e2194018406b954605940158aad078a007c0138055001225e42da883b00d607a41794055803e009c0118aa302ca1bfc5568aa714a6130402a81d516520b8428c83f50b4e1f2c02488c5044a072c4b589670abe1fcc31141cb887624c40e5405582ca2a8c260802b155a0f141e58a7b00aa22ba100c0230555075601183ba839720fc179416580562ab41e28aae825708cc05a87a0825310e422a84328057169c013802b04aa1d0c1368165039608643b280270f1e29c453b87a7155a00ac00486ff00462a5c0ea85a5154608ec28c883f0252259c4b5862f08a202142af88f9089229ac1788a370d5e196c0d081850256011c607820082532ab40138023005600240e587a70eca075411d883f06062a5c7a082e10a6a24c412f812884db2aac3f58aa284bf2fc44cf421984321e9c5568027039600ac0b286ff004614d454b82e116523d0421581d515461efc0248519047620fc094896712d618bc228855f0c12182c17885a10ea2276c27d421995561fac5514129987a0a8c4378cc3053621fc3608cdb004e2ab4015800902ca2a8c78a8acb1c8a0c0c0ea892b085637bc2e887a703963a0c70180231db239644988c510bf60bcc381831505d2178444d863f0da60a3c36d812903b607ec36f8e650b3239ec5238a03102e3bb422c8047122606e410c423b95460124170843b07023034253896b097a110c16741cb8b7e009c01581cb04aa1d0a0e5c16514f620ec11d8aab004e2ab4015800912f2075441d816505e62a8c0e58a9703d108ee45d8a2483d310ac53d86ff03862824449889507da18244c584fa83ab009c12a8aad01fa007a0c8c43f09360e9c11d4129977617e457440a3888a248a02ac8d314f62114094402b83222aac55381650dfe009c0118aad005601542d380a280ab220c26d82e1130601543e583f5107e2314174803f003e0bca051caa702ca009c556802b03222aac42182fd107629ec55184c114a61e9437f81c30f9601241fa8bd912f2308c46283a105d2279432c82f3105a30442bf80a308d500ae2d381911556009c01181d5154607a441f802b0876157c4b541e995462ab40c88aab004e008c0ea851905c20eec0b28aa70982294c3d281e9008e303c00f87750402157c2ea837f08dd08060c282f11036042a0f4caad165214641dd82e1154e294c3d286ff004e07a437f88c50efe04320f4c20106fe134c3e583f5044a00fc00f82f283ab059453d8aa3154e130441d8c17025316d437f88d311a20e843ef8129039719e40e5419182ca2a8c0d78aa682cf1104222816682cb009c5858aac80bb0b841a7805d09b500be12f84d4804f00bc55681e9004e116425382bf05822fa205ec3bd09720a2c20c8164805f02f40138aad005e064453d8901016602bc5a54191805e06441d2802683232a8c05e889f0cf219dc0178aad09b20abc609402f83aa07a40138aad005e16fc0ff402f817a07540f48027155a00bc53d81fe805f075455585351cb2391445e85d11c0635646f78aa3017a1bfc00581e9004e31445448b5b11f61b0423d86db03b61b7c1cb82e111323b6478a8eed155a2494697876d16da07ec7328e7b04fa00bc55187a5017a100c02483ec805f3a0c5238a031df21c8c0c88f410b5e2d1c00c802f198507fe555839705c21c1406e89370d5e09fc36c419195560e5c17083c5091a282c24b8191072a2afc39c827f064a27ea0eaced90b4e2ab40f481d515523d020eac0bd15462ab45ea88ad1d0607fc7218e030ba235646f781af0f4a1bfc3358cdb18a22d6c78a81d519862c7c136801906e909b610d826d154209ec1ba426d9dda39642c4845a848f002c55841d5801637bc47d876d0d822db436981d483ff330c5518aad17aa17447018d59017a06bc01381e9115a314454487a50dfe19ac66d8b5b153e1b6c59b8b6d072e0b847418f15163e07fc5568aa903d107fe7a081ff06ea1c1406e84a100320dcc3578bcf04fe18a20ffceed0a363c0478189d313a21464283824683ab380c6f78df71c16174436d81db1cb207ec23c8e65089900be6f78d591cb2240c58981d51e16140c7808f030c4210944e88df703fe00bc4e4424f8c1e1a72105c1fb105107ae29d892f06c6145c44b861083d302f45538aa30f4a082c55681eb1556009c1cb82e118a22a247418f150f9614d472281e90dfe356472c8ed9077a226466180a110fe2af453c8b6d0eca23546f781fb10e639940ed86f51cf616645238a03050607ac55580bd154e2a8c3d2820b05c2009c556824f11aa286c01a826d151a194c534426d817a07ac5558aa715461e9410582e1004e2ab412788d5006a123450981e9077a1d941cb87cb0dfe11943bb8047177a07640418317050a0b7413642839e821a942608ee103aa140c3108df713ea12843e2815d16ce2c7c66d846713da))) (q (q (ReplayFast.packedGroup 6 0x274c13689e907190cee4bc883b06ed08061708200844324ac110433183f604bc72682d485ff1514552408587a2154a012caad155602140be840f010a1c5c38a82ff108a2a94551867313da0092184caab09422ffc4c642ff95560bfc5528aa3155a00ec1578393004610ea17fc0850e2a2a9429683ed154a34640498d210546085432480850e162ba4722829505260c5c0ed8aa3154e0d446978d3719b2330c13d862b16b22e0c0978e4d155600ec38b8715154a081c40d89ed025e3c543398907155a00d47418e031bde2bac3c3877b111e03320dac81b03690ad60978e4d019906d617889ed036903366fb8ed91cb211e403185351cc216645238999019902165518085004616ac55287ab0cd50986591802b12ba175a066ced91dc20c24455858f04da09841214085955a03345518aab09421464594898d010a255c3d583fa84732a9432a89ed0a5e1f5420640cd954a2a8c55680cd155e0f1455582e50f5619cc3f78674819b03347768e4505fe0d441518d19042a024c3248cd9198609ec6908aa5154618ac5c48bbb03f62ab42e88e031bde0a5436986db03b63b6455587ab04721fdc55242399cb214d4169882b04fa08e455585351c8a2a5c15a42399ab2203c56f8e83025e2aa45238e4d108e398439089991dc208e215acaa50f9e0a8c10a80930c923364661827b1a422a94551862b17122eec0fd85d11c0637bc14a86d30db6076c1698ed9105609f433989ed153a0ad47308e4d025e2e0c5ac86ad1a5d0ad65518f150f56146476c829d108e1c8415a82390a663b844cc8e8312ae16d406f430181fe204211cc8ab0506090c1368f150b1d03365518aa51c8a17447018def0546346410a82950126192436986db03b62ab417f8cd9198609ec690862b17120d445dd80cd007503ee40f89ed0a4e1a8c26b883f10ad033672281fb15462aac55280cd0fee2a92066ce590a6a1b7c41587cf1e2a2a5c01886730f5610741de851909423b6417080fb0d5e033425384d31856121c14283ff081208e4741836285ff2a9c5528aa30ce61ab20d7c6e1133216640d742d58a6a064a049c2a301250b465578a5515890aee47d876c84ef390c0fd41159cb214d408a4267850224da131c26d0485092e0fd882a822b1b7c08a4229853a09f41b041ff930625e426d41c38452066a0b6ccc3053502c60d2882a80f31abc1c5403380f2009c01988b302da02c4551416d955e29ec5e440b1806601e45568aa917aa0f140138975154e1bcc3e5883b15e2254440f83f50cda02c208ac599074901e65518aad117a009c03c8a51006616fc37f88c914f62aac1cb881f0b8604540b68733152e0a842c088cb05c20d1a0b6c027006601e42df88c914f624544a781c31076170c40f897515560e5c2158a510dfe1a240b68a3703fe277c1768581068e232a0ffc8c9038619641f58c20835b18f433041ab8a6a1b8456a827d04c5064e3708ad506c50516730826716ad04660508cc280f32aac557848d0f4a00cc01382ed0b7e2ab459e83c5081e2a9c1fa865d090229743e5841304d206ac1a688bd173e01e40a2852b043a04543ce883b127a1df40a38833050a0cc44fd40339546009c0ff8521103e00cc0c986ff00920bc42c58119014d064e01982f7155d046602482ff06022ab44be87a50a42092c3bb81a105aa1abc3f084a703c20b4443b4033804e2ab40ff8521035a00cc37f804905e22aa40534033804e2ab40ff8bd5103e1e9429081ad155e0f145788afb0a0a0aec08c81930b8a10b419d844507e609dc52d8bcf12ee1f844b181690a620d3c019435b84fe0c821a7c26f06be1ddc43b41ff955a07fc0d6434781060b761ad84c4856b1c841a741af9dc20a5c16e88ab05160d1a0d6c8bd1546009c5538a5d0de609a45cc858507ea0e9c0d68521035e25f455683c515e210b448388bf00920ad20d7c1af155d06b61d3802715560e5c1708389010606b21d3c02712fa2a9c1fa8a5d0de609a45cc8585155a20fc0248477074e0ad615a8830874f25f440f8aab072e0b841d6843100b60d6c1d343ad95562abc3f3840e874f020c26243a59056098a058cab3106a303c05843a184da090a130c261072b1c8417e841d1dd90e364cc858f1dc222aa1bfcee105b90c5e70185d10db505066f7814084c71c6c523828b108e098c785831686c7166452383618e36211c1a7c28b1e160d1e12183178b1e09b218ac8ef11ea20ca14bc2970e390c2614b8efa85fb280c38e42dd94063bea16cce671cf90b4e73286f4859b399473e42ab90de1b0a14ac86f0d81002e00586c0851f1afc360428b9e82165a141cf410d7509b67a086b284bf3d0c2cb42419e861aea11dcf430d650896042851c843329ec55741e98726128a056c0ad154907363bb8aa282f311c4557402f896e00ba064c0c9155504c60988aa6807b00f4551415782da055a044c7cf0399021e0438088806305e401841cb839613f207dc3c301f5075616981a483970a6c38140558f96169c02a419183b61b82022c63b0dc60112097cdef025d05a64be83e282cb25f44454147954e29743368c02828337dc3108e4c825716fc3e587b880f325cc41d893e80d7090410340558a4a181c0b4402b966a18641c64027955a00ac1de816500d601545558027154606bc0958aa680d701545558acb1545015602a806b004e) (ReplayFast.packedGroup 6 0x14d417085a709423bb476c8aa3198614643d58049039601d40d98a530f961c2c30080e91cb2045472285d11bde30f41518d19036a0854012892b18a2046432486d3117a380c36d81db155614d478a80e91cb21b7c0118cc3154614643d5807503661c2c3e58a530396012417085a709423bb476c8a7b1d0605341a880dd00621e845dd86af045a08d40fd84a70c5a20ac22e83ab06160d8a08acbd30cee0fb4741814d06a203740188bbb0d5e07ec2698115176a14ca0a6c5d11bde30f41518d19036a08544958c51023219243698e030db6076c36f81cb1dda3b646968259035616541b189b5049503a60118cc3154614643d58075036603a43fb8cdb03ee3a0c4be8075154614646618e450ba237bc61e82a31a3206d410a80251256314408c86490da6380c36d81db00462aac17085a71dda3b645388b650f06168c3f8853303262a9c06e8031029a1abc30684d3076503a63fb8cdb03ee3a0c528881f12fa2a8c02487ab0a32330c72285d11bde30f41518d19036a08544958c51023219243698e030db6076c2d38eed1db21f2c38587af00aa18045e981930c1a14cc33b89db12ca053421884eb01d2016a0d9c92b187a346462881cb1c8a17446f782a3036a085401281190c921b4c70186db03b62aac29a82e10b4e34847768ed9154e34bc574835101ba00c42ca81fb15d61abc5c184d31bee04bc5da80df0a66018a0c9c97d0b4e168c3f885330fee336c0fb8e83009239142e88def187a0a8c68c81b5042a24ac62881190c921b4c70186db03b62aac17084a11dda3b643d7860d029a05ac1e58136829b34640e58aab0a6a39141a881f5177605340fd81dd0282064a09bc5a70f5e18242c281b314a225f42158259173209142188021105e24845fe828880eb24ac61e8d1918a2330c0e58aa300921eac28c8e450ba237bc15181b5042a046432486d31c061b6c0ed8aab0a6a0b842d384a11dda3b641e2818315522b9c01a8aa71a5a05ac25d807508961f2c2ca8e591d0609640d58601136a1b7c0fd859910561c6c52388471e1607447838ef51dc2214c0978b83127605340ee8cdb149a19544f6852f143604dc2fe438d8ae21ef41dd438b91a6305a0f3c52503cd0de6030858b12c21c2c215851900921ddc1d9864505e2061430586090532191c54a40639c8a39345578063032629ec7414361907e20ec1c040e191220ba428380e1161905ae02487ab0a321c2c3e585a704b22e640b58431107226241e688ff0af5075e1e28afa82e3123c2d38a530f961c2c5568aa9154614643d5804904b206ac01288bd006a01d47418aab0a6a39146f782a31a3206d410a8cc3053619243698d2d1a4234dc36b81db0dbe3c547768ed916da07ec415827d148e211c3908f0b03a23c1c77a8ee110a604bc56f836110ea09ec66d8a4d0caa27b42978a1b026e05c20d5cf011e060a9c4e880030336141c07085dc80eb012453d83ed00ea179a0b5c70b00aa161440f897d0b4e14643d580490862061402d82250ab201a4174831b02d6259c42e81d680c7391472686e11556018c0fb8e830355042e50d8a1302150dde15c83dc84d73464661829b1a422a8c0e5826b06c109ce1398ade86c32b7c49d834d9a322dac56f887502990a9e2c48b47054e2ed219acaab05c2128431b805f03310ade556845f056e0f1421e43339cc217445ab408195560ccc040835905c2074e14281d286672aac250808106b20b8418c42a792c2259c5b042219dda3b6468c8aab1c8a14d472686e115aa064c1a38b4713c61aac00c887504410a36329811683bf2ab41548c12836b085414a41279bde37dc0ef40a580ea1c3c2354025804a2ab405283bd06f104865528aa70faa19542068523022d02960da80a5155a049c0da80a5155a0cd409083c707922a8c5528aa7004a1ef41dd8a4e824f2abc0c1840e8243009455680a5036a0ae419a812715462a942338571051a20ec3de855103420394270818506660ee40908c0d0b0d0a365528aa70faa119c32a8a53004a0ae415385bd05e21384606840d0772148c08b844b0242161a093c335004a2ab40da80a5154602e655282b9077602dc05c8aa70faa119c28c865515060ebc47e828d034213842068529077206140938121181a21a219ac1b5155a002401241b5955a169c55281b5155e0f1455187ab066a2ab40da86f6866b2a9c5728b2e836b2a9401d8aa2814b2ab405281b484530cd422389b8836b2a9410786f7036a2a9a0efc1df15e502960128aad014a0ef41bc41df92561372031ce591c9a018c11440a5804a2ab45558aa3069a2a94339802300121eac5538a530caa1c2c3e48c2d0572186c270884116aa077c1188989131611840cd89470a3202941da8184869b009455680f91545088661e8c51044109ce29a827315550d1e76c8eed148e211c14f87210516090c136858f11563b841a3859f133109ce1398a6d13d1044e0898682804b2a9401286731545009601281b5954a27b45404025804a2a9c55784b302f6123c17b847c80d714b40da806a804b0d340128aa50a5a169c4e5858b030a15841b08779158e2a8a1b0caa500762a8a1a6c025154a2a8c1a6849c81630d8c72180b0869f396403182d306c50d3638a87170b16081a187caa513da0c3c4d542299cc208a21a3c599148e211c390836305163c047818243084e)) (q (ReplayFast.packedGroup 6 0x2aaa031caa30192009437f8063154a009c0608aad026e2ab437f811707a200d42d38126826f007c2d38035060e0532060c0c900c60094552802715461e9c09b80c9004a2a9408b8aa300c62ab401380350eee0c140604137803e2ab42d38035078a04dc25e8307027905363bb813d1316191a09ec7770f62061209bc813181e217442d4131919e13043bb8185120e2a4a093caa30fbe04dc2b380470eea0d72060caa30f4e2aac08a856b12c2143c51e85d3130e03040d64117860e009a08acaab12c2071a074c89105d2141c1fb40e194ba19543e4836480cb009455589610ad62a9c3798a5d00ca0722064c7091559019623f890b121219ba031c02500c62b2c551406395562ab45058aa7004a032437c8aad05722aac5c280e10faa019432a813100c616a46028aa30f6e14642de80bd07e20f14222842c81c322f45524063875e0ae403187e915460c1405c40c9955a103c55540bd8abe10da058c53515a902063ad875e80d32a9c3e4865513da045a031c3d907b61ef41bb4025804a2abc5788016800f0c2c0038b228073141c4e6803880bf0da40ae402f88ba00ba01ccb210a0d00c63b283bd1559009655185190072005c0128aad0eca110415783cb0b4e1eac0248031162e162c4ce869b17c611b40c28777085e191c54289ef0a0e0ba42f585e9129100c600b8765155a0ef42158eed055e2bc478a8aa3061201a4018405b868e10740b5403980720f2c61e82a31a320854661829b0c92348455185191256174400b80251db206d45568f1515e20ef477685a714f629dc5388b650f560124741805f00b62a8a02fce5918a2072c018899d06f22c5c2c5851317c62b1c34d8533154e34bc5748e03039a0614305860906a22d4414983170c8e2e0c0cd82e909922dbc40a88090042023c34086df11d602c2018c92b187a34646618c5103962bb47418aa30f560a8c10a829b0c92348428c85d1002e3b645558e4509420e4c1008a8316c200c402f8d590076380c1a6815d124e2db466d86db16de069426e81db1bf20d2c1a7405b955a294440f897d00921eac5b28a7b0b4e0abc28c808116ca29c453d8aad077a0abc22083cb00461e0c217843b00c627bc22a845d071e0e6412a817515320dbc02d8b02810301a445b858b17c62b1c34d8be5039a239c5e085e5121d01a655584a107260b84064832b0711016e4be86fb06de207c22788db0ca614ac218805b00d20b2c06484a1155500e63b28017804a005c01c8aaf077e13445558287088a2ab422c8432807300e408a8aa280f727c45534039802e00940238025002e05c46ac8d1919860a6c6908aa30076336c13d85a70f560a8c10a864916da03a47418e451bde06d4369887303b6049c05e813d155a2a9c06e8049057a10c455582e101c220fc04086af0e2e0f04236807b05e20dc401c881c824f011c5558535155a053472c8f1515461eac28c8e450b4e1074070883f057207ec4158a4702d63984726812f05ce00641b9889b03d20cd2070caad08b20ef421e40bd804a005c02381ab16ca020661e82a31a320854661829b0c92009400b81711ab22db47228aad057207ec41f8def036a1b4c43981db154603a4741803b19b63c54555892b083a053429a82e10102038405e8c5102ba09ac26e81270d4e06ba070caad107e25f400b8aa30f56146455584a10b4e2a9c5f787cb14aa03842a08c0b0c0a00fa0d7ce4d0d562b5414e816a8357009400b8aad08b20ef421e41938d5605aa0b8caad077a2a8c55584a100462f8409b818105de01ec3098bdd0252011c0b8843f06520d4c1ab832f04b6201c520822a82e3074c18c416b9db206ba0a6c29105c600340df4137907e1fe200bc017155901d62d38074802f005c09b8017022a2a8a09bc137155e0f1438487b5085904de2228286822b10ac2c589610a321eac024899d0c8a18bc1da846d05e2061430586090eee191c1748507102a20240108bc50d0227645f640d58c0e270a00bcaab0a6a39146f78c3d054634640da8215004a24ac62881190c921b4c00b8aaf081e1cc443981db05da0f1411184bb0306356459e8aa70f961ed40be85a709423bb476c8f15085a1114551826b0a321eac03382b709d61b8409780e10356393456a827d0e36097c121823b0b1e3c2c4238a471d0620ec5ff886c80eb1f2c3004063826e2a9a018cf011e06274c4e88507139e1bb42d382a70bae2c3400188e90f820ce406a8532802f00c455180e91d0630f44958c511ab209ac1518d19042a04643248b6d1bde37dc500803b19b6391403387ab19863c54555853500ea005c03a8c3d125631440188d5904d60a8c68c8215023219245b68def1bee2804551803b19b6391403387ab19863c540fb8e8300c6171c5b28a7100ea330c5518f15004a22f43e58192802f04547228def054634640da821518a2046432486d316da21cc0ed8aab0a6a1b842d384a11dda3b6403183630f96180400b89e2822b396441540e98092169c53d82bd07d9018e7228def187a0a8c68c81b5042a24ac62881190c921b4c5b6887303b62aac29a85a709423bb476c8aa71a5e0d442ca85b30b3a018c1108017802e0a9a03acaa30062356455582e109420f145548aa702e205ac72c40319c8a17446f78c3d054634640da8215004a24ac62881190c921b4c45e8e030db6076c0118f151556) (ReplayFast.packedGroup 6 0x2abc52a802d004a005c0be804b004a2a9c5528047155e295400b817d00021e0c061804480032a9400b817d004a011c5538aad155e0ef422c88cf024e000421e82c110c5012e00f813100e226243c18a7714e219b406181470199011e023801702f600940138aa515462a9c339805a808f00940138aa51546146429687a7155e02e429a8aaf005a17447018def05460094013809310fe0a545528aa30c563364661827b16ce178436986db0ce6146472c87a709fe03f478a8e4503b61b7c0448e83009602240128027154a2abc55184ff13da0b840238aad0a32035c3d38017043e062c0c686af0b4e134c1c080df0baa157c063404b9ab22db40fd803d00963984726812f00b60dd205ccaab12c215ac51e8be309fe261a044c025004e2a9406b8088808f00940138047154d02260128027154a00b44f68a2680b72a9432a87c913da054a025ca4700b500b6016802515962a8a016caad1546009401687a7002e05f42d3866b117a2a92016c02d0306005a01ece590a6a20aa016c03d005a2abc01d8aa2807b22f4552402d807a00b45558017009602240c5838c81132e1c012404b917a2a9201ec03d004a009c5528aaf00762a8a01ecaab005a2abc00b838d001e012c0c580bb117a02e4551402d805a009400b817d02aa2abc53d88c9057200f41078641085a2a8c051872707c100f645e8aa4805b2abc0128027154a2d7c0048aa7149e2a8a00bcaad007a00b4557801701f629ec044833a820b184c35740fb954a00f40168aaf03ee009c01240e18a5a2a8c27f843101ae1bfc3d387c9045e03ec070810b119e0bc40828206821716b44c782f1020b241c47f40fd8b162f8c10340cd955e294428c8131119a20e447f848910b60bcc0cd8a3713ca25b420885470c3a2aea038caaf119e0dec038813080d703a40b2405996ce0c0c5e6403f804e0c0c4be811700d600fa015c5190f4e3c04781802b04c2274c4e8841505d21ba40cd403d805a005c181803d008a011e11c8aa2808b169c3e58aaf0dfe009c52a82270b0a0c1c02a801f0a561e9c5518519008e12f40c284c30e9604143a3403d802e00b401e8f150f9e34bc55383030b4e24ac628810b1c063a0c6f78c3d05462a8c66180d715ba18ac5658aed10fe2cdc2b48aab1c8a0a54369887315d6076c02c883f019a14bc12e8044819b009c66c80ed056901666f78c3d054600f456e887f052a2cdc3698cc315da2a8c315856910e6005c5658e4503b6042c7018aeb1a5e31444958aab005a3c545538e83025a3364076812f1c9a1fdc066404592fa0d2201ec10b154a005c013897d005a2abc18383030b4e1bfc5518acb00922aac0868a77025a20fc09b8aa7154a042c00b8aa3005a0c0c557812d107e1464013897d0f4e00f420e802d155e005c085830319b62a9461e8c51125604642e68d2f159234dc2e88e031bde091c15d86d30db62bac0478aa315962aac722810d1e2a29c453b81fb0a32330c013897d060e2a9c2d387a71d061e3c3be8777008e35642d18367098604bc44d8111020a016431f8e4d09be19a405886a7008a291c0c9403d92be03f401e4137803e294440f82f108ee0bcc2fd814f0692224c2d0814d119a1222096c0170216009c08b801f103e05a44f784a6822f1164253410f804e19dc3bb84a7120e206422c801f0fb504365518049154a009c4be8aaf060e169c37f810d107e043c5578aa50092009c183867708620a82087ca850ace0a8423b88cd029a0d22086caaf0dfe1e9c5528aa30092009c183810d154a009c557867708620a82086c401150a159c1ee881f021900f65528047007a21c2086c2cf094d00f6086803d0691042e00b85a702161fac551410b802e1e9c0168aaf0dfe042c3e78aab154608bc1dd410b917a2a9205fc0dd095502ee22b82b907a60f54032c3af164d018e55388cd04ca10c2016c02d004a035c01680250f4e018c5528027017622f440f80bf003e019450d8a130b4e1b9c55185190c7e198c42e8c0f021501965828025154a02ec05f801f00c600b445e8aad004e2a9c379866d0f02019401a81311545019655280bb004a00b4013870d00c903263f58aa2817f0094031802d117a2ab455180bf09621c9455585a70fd502fe0138aa70de629740e4866d0b061e042b3810f006a053205dc3c5155901ae379874b0c9a0822034c139017d00b60128063155a01a4064812d019200940318aad00d20f143d381170b4e02ec392806b0962207c01a801f022a00940318aad078a1e9c03481170b4e02ec392806b0962007c064881f006a286c5518519092a1754174855f027a29a4016883f02c904b63fb8aa4822b2a8c3d3830701d2059409e884f097901ae0128063155a01a408b85a7154e233c0358063155a00943d38069022e169c18280ba80d701ac552801f044d03260318117004a2ab403487a70192169c50580ba81932ab415c8063022e29ec01287a7154e032445e8aa5041e1f241a183af07b902ee55581150ad6258405d4117804a2ab42078aab0b4e1fac55140c9804a2aac2d387eb154501a6013870914ee286c5098aa9154a0f1417b8701154e1f2403482f7091e0b6a034c0690b4e164c32a89ed0a2a149c3a7874901962df430a815111d2176a060c303183102fe06f80bf0335018e06480251546018c55683c50b4e29343f58aa7025a)))) (q (q (ReplayFast.packedGroup 6 0x44455780a30856005c4be86ff14a2207c1e5801f13da1efc4fb852f072217fc5388038803f2ab40008441002e028c4be8111155e0abc40f8aa5003e022c3ee804505d22212088caad00020abc609408b802e25f4045402d8222005c5568001155e1bfc016411195e20002066c0170b4e046a051c0a303be0002045c0170132022a051caaf0002031c5bd80a3002e2ab40668009170d028e1018aa4811b01ac051808c821b1f3c10786a080cf019c44e882b16ae291c73089990219043e01e80f2821b0a7c5bc829700d201ac11d824281e72274079410b80662a9433987a517b60e0a068c0d1148d03ee55287cf05fd036e59f8aae81af14bc0ff8b9b110d029e41f883b087500ae44e85d114ae07ec415802a80bb017401982391545017602e813f154d01765538aad001200cc5528aa309fe01742d386ff0ce62a9c0c78aad016a00d44f680d70a12061454b8aab147a266c2b187fb12d2036c17484b3014e1f3c07d883f1635029e55289ed0a5e153c09a80a680bb2ab402e8009154d0176557805d155604340858e59147a390c0198aa51546330c06b84ff1db2043c552867313da2abc024891f129626a44d98488821f380c2e88def19b2091c10d8aa50c561cd415d86d30db62abc32284ff0ce61bfc1898e8313da31443e7852f0856309c02487c7163e0c3c3d185cb129615a42b98a5703f6040a086c05d15562abc37f8aad016a0c4c480410b80661fdc55240ad8416009a02ecaa7016a00cc552805d13061f3c29789ed13960f8c40d8815151a02b43398aa2810f021c55640a7954a22c431280a70fa60792083c60f0385040e2cc80a481fb161452a883081f72a94366869881e739647218333059903467218067113a390c555882b059a0514264407f9e023c0c20f89e3084601fc1ac80d10156033c55c40d180fe0dac06840f184de2c72068c0d1015503b672c8535169903a64158a47004f166401340e195aa0acc16c40a59dda14cc264882b0149037e0ad8198818f2aac5658aa2810f0f145104027908e0bf40704017802e009c0124017954a005c0638aaf00762a8a00bc017010e2ab42b8800105522b841e48a20810f00945518acb1555005e00b8aa5004a009a015ca4716ae03a200bc0251546031c55784ff005614344f6852f010e005c0c240a58e36037a015c0ed155a000415782e1072600ac052891a81db00945558acb154503261bf80c881bf016c52380df04850386035808904c5032607080c9083a3bb2074ce6113320a7c07040c9852e0322070cb790e42016c121826d011a3b6443e40df817a09b2066c6ff180d032602d806b0741031e0008c13155a0abc00040c395be073c05d40c1948e02f6423806a8017238c00540bb86aa0d9c599891c8173169c5d8408f905602c42f8808e8117022c07940b79a5e2a9c1a882aa814f07f455240a585622982051c41d1dda21f2049c56f167208c2047ce4516ad01ce17c818100e501b6557806d014902367868bbe81133c2c14140719e160902035cf0b177d01a678a825e80b73c541454059811e0b4a025c1db05a5011e04786de8083075c557403f82522ab2016c155055e2882015c0b70479005e3db851912ae02f2000c017000205ec023802d0fee2abc0238025002e05f40258aa30a3200ac5578047004a1e9c00b817d0a1e029c5f182f0805739140158aa31136330c0208ed91dda3c5401f404b9556029c2c580c91316263a022c7dd0df610b2020c01700022a9455683bd08b210f416082bf09ed00fe01685d11c0637bc61e82a3154a336c0b6887f052a09ec5b385e10da61b6c0ed802b013202342998047155e07dc7418001004a3144022892b1a5e17b40768330805700b401587f7008d00ae0158aaf002e05ec000402b955a000400b802b05820afc27b402b804a2a9401f801f154600b4023881f004a1e9c2d3897d060e03a421581690056012408789e51072241c1788115097a0c8c060862f13b621244ca831d11f100fe5528117002e000416082bf09ed00ae0168047103e00943d385a700d50006012800115562b2c5514001955a2a9c0238af9004a2a94015801f00020f145538047007e20fc41c842d088a12f44c78226807f2a8c28c802b00020f14553804714ba207c012803f0c7e010400b87b5000100fe0128aa50056007c551800105ca0f14023881f002e1ed401f4041981a25dc0838664807f146402380250f4e10f460687db059e00fc0208bf503d100ae01584d0807f00943d389570b6a01a2015caa500022a9c0238025005a005c2d380350056007c0988aa28057116423a87a702fa233c0158197032a28b2015caa30eee1e742b3813d097a1ed421a4001954e011c012801702fa2abc0158aaf005a011c0008aa7004a0382015caab12c215ac168850f0aee28f409183cb130e040c07880a3034e068c1fe40019546169c01685d11c0637bc0128aa70bf20a8c69682ab154a336c0b6887f04ae1b4c36d80011ab22db4575808f155e011c76c8cc304f607dc74188cf019206f478a8e4503f6012c538805913ea04bc726802b008e2abc5528025154e295401f8aac80573bb400f802b05a901665538047004a005c0be8b6700b233b467786ef080a1f2c3a7807a8097011c5538025002e05f44f9837a80032a9c0238025000216b42d8879106f500065528047154e) (q (ReplayFast.packedGroup 6 0x6e00d803080a3039c19c4013844a06ea006c031001a004c05782d6809b2a9448f86731545010601688ad008205f40198005154e1c14555839705c212840798bc703e6014c19a4041805a22b40028aa7005a2aac170803301060e5c3838a7b154616a44d387b9005e1c141248117125a30a4079889906ae0d4c3a98bc700a6066426587cf01d603d40a581b1047e2ee200dc00515522a9a002c02d15460014383870b0145001601685a912f200141708aab17f200b453d4005805a29ec4bc802d0066092452985a91546249411980b50e7e01e400d800d030201dc4fc80730f861cf438581bb012a14c4297852504a21724347810901fe1dbc0408213000a01040cf8aa3107e0abc28c8957049a179a020c549100e2ee40208148803700b401985a900360b0435780e517f2016200dc079016a00cc1198249005a16a42a48bf9155606dc1cb8083094224641408899063600741d8835700a60664075804d00a206c400d8205116a10ba03cc02d0b5203cc41d8990805b01e44a280b9155e00fc551802d0e122a9c0be812a80f320ec05c8aaf0b522a8c03c89510e1205f40bd87b5154e0f1411184bb12f601243e584b5182610b4539844501ee25e425d8aa712a2155c2bc8c2d0eae2ad438c8185100a055a07bc0f70c9a1a5c0148af481ef059c216407981722abc55583970926020c18d807915562abc249808301720e5c18d87b5030e03dc193891901e61f8207bc0f7155501e63f684c707b20f6c19783270fc207bc03c40b985ee2aba052c2f504f1021e043844108c2193a029c0b300a501661198aab01e60412023c5d11c0637bc72c8aeb008e016429a8276809f013c037c8b7002e22ec17d85c511aa230c460806f05f622dc00b88bb016a1714119873f0f42129c4f7845915462a9c4c188c30e160124178894b04b22b3405c406f954a1ea455289ed154a1f3c0a9806f0ca2241a037caa50f9e260c13a80fa809f22dc00b88c31182013c45d88b7002e20fc17d8b07101222444b089e0809f010c3d482c1057e218c11980b504561f4c4f6804f14a61c2c32a89ed0fa614bc35687a1185a17f4551404f954e1c1c38286af0c4e0c040a9404385820afc43188b7002e08cc05a822b0fa60bec55287a1154e294c3858aa30092252c0d0865300de1aba00cc019154a18ac55140198032013c01f8aaf14f500660278019004a02d4119873e80331e2401f8aaf009e009411980b50f422a9c529804302320f2c5518ced0dd6046c5388a77155a012400c821d0266048c32d82fb1296068425381270d5d006608d8def004a017468c800b009e08cc05a87a11a5a238c00c8aa315422a9c106865f0da6010c01f8aaf155a2f542e88e030db6012453b8a711d0604641e58ced19de1bc40dc86eb045605fc0c086af18a22d6c3ff8bbb023a252c21d80a5072e390a052c03f155e294c2448a350aaa13240fd8191007e2abc5298489146a3b6455d840b17c216644b8824f01fa3964052412780ee1a7a091cced19de1bc451a8abb0aaa102c2538971049e20fc524411d955a05fc0c086af007e2abc0128233016a1e845538a5302320f2c5518aa1094e2f844f7828c808704740128aab072e02d421d811d004a2ab415f82c100861cf208ec03f155e013c53d4043955600941cb80b50106010c1b9801909b60b8418683ab0636126424f880682332ab408c803f155d0466027802514f6037c0278a7714e2046c0918127038204741608118823b33b4012804f0e0e2a9c52987890236070408c883f057e0472093cced19de2a8c37886eb1576155420581270dd6102c6768cef15461bc42aa8abb03721a5442e8b811492041c34e4127849e2f344048bc4824700940278707154e294c53b8a710f1233b46778aa30de21bac08d89711576070408c883f057e0b0408ec73d0266048c21984450239048e2bc875d150d0466012804f14f602d46778ced02c2010c21e845d023104765518cef19da06e417485190ff9046e012804f155a29fc5858a7a809f013c552862b1545046621d89330d51013e012804f15560e5c0278aab004a020c00c8373061a131402782e11555045e1338aaa81b72aac24982e50635013e0128aa3007e1c1c5578aa701b62dc4027803f155e230c02482f081b700fc5578707154e294c08b80db0e162abc51a8aa30c8a2624553806d0dd60124546842b15b6102c0ec86b103da264c4d288e711e21a045e640db8e16294c32140c78fea1f6201fcaad007e2a8c5548239154d00fe0128249078a2a8c0c18233016a1c1c1158251154e0bdc06d8879104e00fc01a84a9175e29ec063408183f202045534117955e294c454404f809e2aba08ac45707a9013e529857c809b013c02681b0806700cc00f411185c22352082c863063d007643189e702e5006e00e801b02b20472079caab04fe06da06fc0b500ba08cc5558083072e0b8426d892d01be10ec194810481bf05fc56940ad9776295c05640c78716179a015ce030055014e1608052814729ec095408b85560a542fc8d19042900ae6f786db005501166f78e031cb2390c0fd804b0b321c6c02d824304da01ac4238a47105609cc0794025803e0092020c16301bd00e61e289d48063007c012402d891e010200fc0c7003e16ac5568001005a2ca200fc01f0062000200fcaa300022ab422082af085a) (ReplayFast.packedGroup 6 0x2760028b3c80af015c557409b800a0e72030c061155d02664638aae812b1ae45574087824a2aba042c005130101e641e8aae80ef10ac5574073800a2752037cafd155d01b61648aae80cb1914557405197822aba027c58b155d010e0028b0480770014572403992962aba01ac925155d009e3cb8aae80470014111402180762aba00ec717155d005e5388aae801729dc557400980722aba003caad000203e2001c68d0d8d00065568001000616fc5474003800601bc0118001000a00940038861001600242c58007000601bc0118001004a10ec4b380170e0e27b433989cb0f9e14f4024852f151a00d4163879f0c4a0ba43498691080d005e0008005154e119c024817880172a943838aa714a614dc0368087094e0f2c4c48459181a10ec4b387cb00922a340c2825903b207b435882e91326269447888e713fe121a004ca7f0049001e012870b154e1c1c552858b0f0e2bda001c58b009211b415c858b107e00940018001000a14dc4c58989151a009402e8233057e0b04024817912961a2c00e4003954e1c1c55289cb0ce627b43e7852f018e013c5468c27046207b42294001804a08cc5b287910ef21e0c3c78aad00022a940198bdb0e0e000c55389ef14a6129c15f82c110c6162c0248043000e0b040d086af046e049a003c18503b200744d08a66800700245568a7b0ef21e3c3c18bdb00022a9400b89010ba2380c6f780331a32002c4718c5116b6192436986db0e0e34b43ff8049154e294c3c88b65004239647418a7114ee001476c824900a22cec0ff8e4300ca07fc7218b3b12e2260c55689010ba2380c6f780331a32002c4718c5116b6192436986db0e0e34b43ff8e59154e3a0c44b8517000620fc42c87fd068a276477685ef0e262eec0b7853b03f6011c59180e88007000c7218aad049224042e88e031bde00cc68c800b11c631445ad86490da61b6c3838d2d0ffe396474184a712660e7c22c845508ba16440038eed177607ec0238027148e20ac0f585cf0ea901960328aad0e0e2a9c5298233006620fc15f82c108a6218c60a8259037601dc5f04065894e24cc22c845508ba164412c8bbb03f6011c0814051955a29ec00487790f1e1e0c5ed8001154a005c48085d11c0637bc0198d190016238c6288b5b0c921b4c36d87071a5a1ffc0248aa714a61e445b280210b1639640028051154e294c04e864d00e6262c31c405181aa14cc55682491db2240474184c9173a20fc05384a712660e5c22c845508ba16447218eed015900760cf857f044a007200bc707154e294c3c1879116ca22dc3d78021044e1f8c4be80a901f9000653d801712ce1de43c7878300022f6c556800900f21e445b2843b107e0b042c5804f0a1227b4297805108a613b40f68931030a068411b4051813202741b6401794f61de43c7878300022f6c556800900f227b43c88017072e2ca421d883f0a322e0406b852f01320db200bc9ed0f062d940328085004600243c88509013a026c448881500a227b43fb8b1b002e0d8417c870717c20ee2042c0250e0e2a9c1d189350caa036429785fc80cb2ab4004804f13da1e3c3c18a7114ee08c40328809102a14bc16383e312e2038c25f40658f0627b43c7823116ca2ab43c88509009e162c01a819a80030194000407993da2a742938773154e1c1c0664065804a29ec53f8aac80a320544f689830a5e0f8a01ac9cb168100265568bd5154a00d45568bd5004a29ec55682b90046067403281150876259c552878f0f061de45b289010a2200241e484e1154e30342ec8a530caa08a4089403597aa0024553846714a61c2c17886d1068213840904021954e15e4028868e800b0014556401b954e1f2c2bf868e800b01e400d8aa315522a9c03c8031007e169c1e2800515562f5417b803513361f2c3858a530f72012450780850042260c2e282bf0f6a21e404a83c5033e078c4088602812b06140d086af0fc2049a010c04915561914553870b0f9610ac52980a3012a073433b857f00e61a3c19c811f0041025655387cb1781008655588090042050c4ad84e8810b2aa4553870b0b4e00fc3e587b914360f143b2800515560124042807917aa00d424783c515522a9c52987b50ee20a64065818501fe067c40886ae810b10b4042800515562aa455380790062169c4048bd500920bdc01a87cb0e16294c2e28983014601cc1f28298810b11145e24073954e1f2c0c285f703b214945984005806201cc002892880e701cc002c0791552001455340738106124c04282ed072e0c6c02c8073015e13bc04a82ed00b201cc05784ef09262aa455387b50d5e120c0d08aa3006a01240c281e3102102562e28327012a120a051caa70af21dbc347407385da01640418493010a0e5c18d8a91070e1ed41938329090601cc2774085810a02560128aa9154e1c2c0c1809501462a8a042c079003601e40128aa317aa00d410b84ad078a0b9424280850b4e020c4cd849315522a9c3e5870b14a600fc57889251436012412c80b900662a8c0418aa70f96155c358857f05d21a3c18a8c01107e1714521842c817307340c2846501de29f204ac2e500b2020c1cb83c5092606240c387b504e21d14040c73904fe0c941904079807e2aa4553870b004a2a9403c8035021a24a203ccaa913962a945538467145501ce05782a480b3003c00882c10db1))) (q (q (ReplayFast.packedGroup 6 0x16c01280df1559005600a8aa30ce6006c5524015802a1f3c552801b804a001405980af00362ab200ac025000a02cc0578aad002a008c552801b80362f1a00ac025003a01cc55580830036026a001c7cf0a5e00540248003030900ae02d8025154619cc53f87cf00a1000e4f686730ca2000c036402380562a8a00cc023000a009400f8a89042a02843248b6d1776356400c87070e820d52015c9ed006200ac04787cf00422aac0288025000e0e5c05a8791014e035a018c025000a1f3c015870700a100ae3398aa280432a8c00080208053116405f800480470d44002401f9a320076003801e802f380c003caa3000e2ab42b88025002e1f84012805b1105005e02d8025000a005c55286730f9e0074012805b072e005c55287cf155a0ae41708088803b020c0bb8ad300e6220a00dc0230049005e5ea8aac802b00745ef4007800e2aaa009c013009e01845514013800a00940ba8707154a00543a1878f0cf61e3433e81c5002e0094002806b02ea08cc02e803900fa15fc00940179556020c25080b6802b001401287070d590046741805a800b2ab45518025000a004400080de80230094553804104722a8a002c0051545002e0128011002a0afc4d74005954e006c55387cb00d6169c5a48aa5006634646ac8c51002e2db4012800500b602bc55387cb0b4e2ab403c860100d60b8402c8b49154a00cc04183970a6a34b468c8c5119b62d6c3ff80510cf23564544808b0dba02345a58627001600cc68c8b5b01862c7c661400b801625f4134858500aa018c01f88e105ba20ba005c5d1062e169c02d8aa70f9601ac55680510cee2d2455280851d063964005883f107210f403084591c8a3bb4015401b9556013c0304005804a2a9c3e585a7155a01e46ac8d2d18a22a2404586dd062e01ac5a48aa50066020c02d82e1072e346466d8b5b0ffe014433b8085009600dc1c389310942001400580c300ad005e54482150c922d6a005ce031bde227472c8ed90ba20124005801700b63a0c553806b011a2bac02380310b32291c04380ed16ae391401c804f030a006c35880290629001601280490016005c1708397154e01ac0468077007a16141958029098a0c840338315050a20cc46f88ed121e01ec0808005012901e6012805b0221014e029802480b7016c04c8aa5154616f403c800507da2aba04dc0250fc21e4c0be8ad2813300940208aac80a7014c5f4400f804a08fc0af80d3001d001e0028006806b001401a404b800a012a01fc005007d00f6002803c8127001416f4001800a0002027c005009d01860028060811b001405c402b800a00aa022c00500890226002809280d300140344087800a0322031c00500c50216002871080fb00140bc407b800a265a03cc005013101de002808680e7001403c4071800a01da037c00500dd01b6002806c80cb00140324051800a014201cc0050071009e002802680430014010406b800a0df200ec0050039019e0028a30802f001400b400b800a002a02dc005043100c67018def0ba222740184057963e330a026c0e101622aaa002caad155201340028aa4809b2a9c32a800513da013201ac00106fa14dc01a84910b6e285a025c2191201010e76c837f072a023402d403f954e02e41be826900d100f655387cb00f500ee0258ab70321003672c8e03034a043c025800c803f2ab40198aa500ba1f3c2978aa30ce61e94024801f078a0bdc380866b0b8216dc3568905154e153c3eb8042803f00cc5528aa30ce6007c555852f0f9e012402b85b7015100c628f803c803f00cc5528aa30ce61e9400f80c5154e2ab404e805d00662a9455187a5003e0b0c335401f80662a9455185c10ce6007c2dd85b7169e14bc0ff8904805b2a9c697838480472aac17580f2801f07c41294005800a2a8a006c59900e1002638d80ac800b00c401682f7000a171415f82c10135001617b8005078a008a002c031049200cc19380c109662a9c3e58e6d067e396419e84bb0ba200c401689291c0600346f7803f1ab234646288a89042a0a3c23d86db07560ec44c180851dda0bdc0448e830012003c008805301660b0402c8bcf03c2390c1d48a57078a01cc01d8977018e028c0028aa718a22a246f785d10a4a08342c48b5b0eb204ec033400587d22ad476c86970b322d6c3248b6d03f620ac52388470e4200144f1830b00fa084406780aa800b01ac002400985ee002419380c1066e0bdc0c381890f6a296c00680bc818f206c1af80f107c503060188aab072e020c06d40a3954e1f2c05185b7062102f614284730f6a10b42228bc480e31c6c03840ad817a016a006c031005a0abc1cd800d05ee17141c180b309de008c0638187066e296c162842c8113012455140718182016a034ca3112fa02b2002c00500e2022202dc00500d2016a03fc07f0049024e00f810b155d023e0498aa4807b023c01e405780ba015a062c05d165902de02e83ce8117022c05b409792fa207c04b85250a2e03141f181e713ca041a062c0c512da1042030c7cb00c21ddc0284005800a090a066caa5006629d2065caa500663464471405d80ba007a002c26d000a08ea004c0050011031e0028708800f001c557400180022aba016c005005902e65298aae80cf001403340ad81fa2aba034c00500d101c6002807080c7018c557407b80f62aba054c30f155d) (ReplayFast.packedGroup 4 0x33400e8025000a3c047818425084e107c124802f00460094002802f05c2128404183970492003c029809f06b5008e0cc84cb0352024403f401d88f6390c36d8a57003a16645b680230056002c0008060805700b46288b5a8047002c0038011002e390c00a8f011e06109c4e989e9005237bc72c81411cc226640688042803b007c0b686488007002c000804f0046000c00e4029800a016c0128aad00562a9406e8768802b00540038005004a1c1c3fb8aa4802b2ab400380150fee2a9200ac0151dda006e01280050e0a00a200ac005003e005c02d80250022002c0038aa30126207c06e801b002a390c6ac80671db2330c10d8215052a0194038891718a2006436e86d503aa00ec2cc87690282013452380091e023c0c29989d3139e025a00dcaa3003e3564018801b19860a6a018c02d02d9009e00f8d59005a330c450401b8036002c01180348037336c00f800b1ab2330c6288b1f01762a8444d807500d10056556801b00290076339806e8037001400380dd0fee2a9200ac0250942020c1cb8015004a001402d83970e0a2f0a00ac0af01661f8435782ad0c4e1ce413f832d0641002e02d8025000a00740038aad0e0a0054555839708761abc41f82e100b2002c27b801b1262020c06e8ad315462a943978b750ce6008c3e780268037)) (q (ReplayFast.packedGroup 3 0x16002801b1dd9001600f80170022001c00580150ba200046ac80291bde330c10d8215052a11ec36d8aa3001e3b64006805b000a0094556800901ba1c143578abe801b390c0068013004d0026002801f002e002c02d80250ba200046ac80291bde330c10d8215052a11ec36d8705155a037435783c7014a0bd4010801b0e8a336c7768c5116b6006458f8009072e020c250808080130044003801f001e3b640148015008e16640048a470002356472c8e43008a07ec1aa805f1055000655180010015003e551800b002e004400f80011ab200547808f03084e274c4f4804f005237bc2e88aad1cb23b640018aa50196) (ReplayFast.packedGroup 0 0x45518aa5000500060008aad000a007c661821b042a35645b6829b0c91))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000a00008000000a000000004000020088000000020140040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000a00008000000a000000004000020088000000020140040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000a00008000000a000000004000020088000000020140040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 44, 53, 87, 91, 101, 122, 157, 159, 187, 205, 207, 228, 231, 234] 0x4900000a00008000000a000000004000020088000000020140040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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

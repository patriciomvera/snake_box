import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043c861) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd95ab248)) (leaf 0x3783f0600bd1742b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19222424809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10116f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5388)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e88c)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c4768d1)) (.fork (leaf 0x15626c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x132834))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c1b827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x10817b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd159b244)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc2b853)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcd593242)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1151dd)) (.fork (leaf 0x1021c434851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe9dcc252)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c66851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf15db256)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb024a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xcb58f240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c43786d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b897)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123816)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239452865)) (.fork (leaf 0xee1cc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xc05792f0)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x144858))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xcf597242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61d439853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a25449815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c234467851)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba15426845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043f861) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124898)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11b806)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12c8a8)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba56d236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23bc758af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12581a)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xca58d240)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10716f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe75c7250)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x79072)) (.fork (leaf 0x1c629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de33c5788f)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2444688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe0dba24c)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a432829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd259d338)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbf57723a)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1b23542c855)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xce595242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeadce252)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x16a29451825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43a839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f87d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6565234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d197) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf25dd256)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be344678c7)) (.fork (leaf 0x10218428821) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbd5732e4)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac738af)) (.fork (leaf 0x18628c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b124a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x121812)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be35c678c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1298a2)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e43b859) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c4f89b)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf05d9256)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da39452865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc157b2f4)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1942682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x114a27)) (.fork (leaf 0x13623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b736c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a433829) (leaf 0x107607262))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10317b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x122894)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc29833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1322240c809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1131ed)) (.fork (leaf 0x2022043e841) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8569236)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf45e1258)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x112a23)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12622c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd9dac248)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc9d8c240)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10416f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2ec5a8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca19422825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6604c)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc2d7e23c)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1111f5)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d5254)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x11519b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc2b837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc2d853)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x19224444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635469853)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe15c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcdd94242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c428831) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021e43a859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x17e2dc578a7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15e2444788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5d64234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c821) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdbdb035e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcbd9031e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437869) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba354668c5)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c2344678cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61ec39833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11a804)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x87)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x104151) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5786f)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433849) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda19416825)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x122814)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac738e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e234467851)) (.fork (leaf 0xee1bc33827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043f841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439865) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb7d68236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf3de0258)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbbd702de)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23bc678af)) (.fork (leaf 0x18622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcad8e240)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x108a0f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1478de))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1662ac51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c71867)) (.fork (leaf 0xee19c2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc357f2fc)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544a855)) (.fork (leaf 0xf61bc3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1a432845) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x85)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c678af)) (.fork (leaf 0x19226444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12689c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1e635469893)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xced96242)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1da3ac728e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c64851)) (.fork (leaf 0xde1a433827) (leaf 0x130830))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4888f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe45c1380)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133836))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x124818)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12c828)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbdd742e6)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b1360)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x121892)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x10e1dd)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1de39c678c7)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e43b839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x17a2d4568a5)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf24e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea19422825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e80c)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x15623c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a432849) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c17827)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd0d9a244)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xed5d3254)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15222414809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1161ed)) (.fork (leaf 0x2022043c871) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd8daa248)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb8d6a236)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf4de2258)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a44ad451990be0a2a28bc73315921caa28ac8e11169143635e8ab70d7d142e415882d1461091e123828a8a0710ac53e842c8a030494257819489ff2884338876e8407080c51041ff83fe288227ec4451506111a27dc85b11b222e227cc6f313ee1ca227bc863051513d62aa84f392da19a44c9895489e30c5429c4207944208a41034295840e2882147c295051e0a22277c427085e031c22882ae89430a7c25044ed93f21ca2275c2eb0dd618bc31444e9944a1bac273c9d3137d139632586bc89c7044426f44e185d618bc336862889bf0e841ce82ae89bb27344bc8a0c89b700244ca89ef1421136651289cb13ca134226bc81f159e208a269c9d313aa0d9a268c9c31449133e485890d0515133641788290579132e4c5881c8993234c46d8a308963230c45e8a308913288c241848909430a6414444998c96243431444978bba2874060849181c6039415744899446287424183e305120944161448586560c9c1444483943a0f8c23fc07d017111f650e83e3010602e223cc2f905fe0aba23ace7f1d1d0dce1b98cf088db0dcc677446986e633b2233c37319d510f61b98ce886530ca460144398652300221bc32917fd10ce1948bfc88630ca45fd433386662fd2211c33317e5107e1998bf0883b0ccc5f7441786662fb219cc33917ad105619c8bd4881b0ce45e9440b86722f42204c339179d0d6e1ad8b80880f0d6c5bf43fd86b62df21f9c35b16f507d60fa8b62869f0d3c5a943eb869e2d421a8c35116890cde1a88b42865f2cd41978337164d0f7e1978b2287a3286c3f043b7942e177a029ca1900a50ece04a83b18802035a1d6c85b11b222c21d3c6c7154a1b121c4c60b0ee10e1e19a828886f70b5c2eb88510ba50dce672800119cd0d7e39b87390e761cf415e8843108a28c21abc0d7007e036a1a6c90f12220a2a19eca2305860184165433997960bac5e6433397d219445f5432d97b229745ed414d980a0534603432997ee0bec5fc400b970a002c19d835b176a0ca45b98b811722002c5db8b9717410ca65d38b6914aa2daa005c35f06e60d6c5c1833b16ea0d5c5b3834f16b20d34196833306720cf4194800b1d1a3a2c574400b80162bda194c32916090cf619e8b0e86730ce458e433386662cb2196c32d16790d361a68b4a86e72e145ca435f972e2e92197c32f16220afc589432f865e2c521adcb7705de2de219dc1f506ae2d920fac35b06be0cec19b832f166e2ce45988b25164e2c8458a81f516250d7e1a88b4686b70d3c5aa435786ae0d441a68b4886af0d3c5ab4351967e000c5a0434f969a0b5c5a7434d865a0cec59d432d86660cb4595433386720ccc58d4339867a0ce4586433d867a0d347458e8915cd0d360058af4867b0ca4581433b865a0cdc594432d86660cb458c433386720ccc585433986720cec7448e8715c90cee0058af286730ca45804337865a0cbc58b432d86660cb4584433386660cdc7438e8515c50cde0058af086670ca457f432f865a2c1c19783331d063a0456f433380162bb2197c32915f50cb6196832f1d0a3a0c570432f80162bba196cafd0653286457c400b942a2baa004c009153e002a190c009153a002a18ac0091536002a184c0091532002a17ec009152e002a003c00914ee002a002c0051482001a17dc005147e001a177c005147a001a001c0051476001a000c0011472000a175c001146e000a16bc001146a000a15fc0011466000a15eca1b142e28b2157ca19142a28aa145ca17143628a2144ca151432289a143ca0900150a16477800a850723ac00542818fca001a13fc7b3000509f63d5800a84f7197c00342758cba001a130c657000d097e32a80068493194c00342478c46000a122c6210005090e30f8002847f17fc003423d8ba2000a11dc5c9000d08e62d080028443167c00141f98b3a000a0fac59b0005076600385990009075e00385950009073600385910009072e001858d00010716001858b0001070e0018589000107060018587000106fe0018585000106f60018583000106ee004857d00150686004857b001506460048577001506362b7800882ff15b400441638ad600220b0c5670011057e2b2800882a7158c00441378a6a002209ac533001104ce2988008826314b4004412f89a60022096c4cf001104ae26580088253132400441278816002208ac28b0009041e1448004820b0a1c0024103850a0012080c283000903fe140800481fb09fc00240f784fa0012078c249000103be123800081db091400040d5847e0022068c23b0011033e09a8004818f04cc00240b582620012058c12f000902be0968004815704ac00240a982520012053c1270009029608280008147040400040a18156001204fc0a900090276053800481370294002409981460012042c0a1000901fe04f800480eb0274002407381360012038c099000901be03a800080d701cc000406980de0002033c06b00090196034800480c7019c002406180ca001202fc06300090176030800480b7017c002405980ba001201fc05b000900a602c8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x264c35e4009801214fa401c29b07591f9e51289d1120226fa24cc2eb09311b9e1c98a8307290dee30686e706f51f96031805901bd1f86039809f07211f761cb8a5307211c564598aad11711c4e50f8715154e1c4a09cc2fb08a6046c0cb81110271159e2b380dc8a8f24342a340ad85de02b2388c711143d1c3e3878a1e8f5b1c5450f4007800e1eb23edc0010f6915a61908568817b02f450e476d8eda28823b4c7691441136e46f84da8497000412545f3812e286c2f947d59016288a3e7c80914451f2e1758108881f0bf4207466185f619823e4c2d700ed02de05b8a1c8183030450e47c7817228723e2c0bb143902fe05f8a1c85870b0c51147bb857e00aa3dbc2c114450a36002828c89ab0bec09c430986121352036c00300d918a617586288483001c12042c98592288a162c2c514451ece4018a228f63201c51147af938628923d5c00914211e964de8a248edf1dbc510470d8e1a287a3cfc9c514491dae4e08a248ba726fc5124205840a28822b9c2d70ba5116e3b58a2088af1d9c510440d801215ca1fec45708b628ba1a8c40d06a22f0c5dd8bb901d628721a8c3fd172e2e6c5c283508f3b089c10445899b3216246cd478594421da455e876c85470a8c15482888f07149c09285ca8f0308c402480d68da330dc3688c388eff00242a585728a03019c02d85008b470afc2df85a28eaf01941574753931a254231cc639166514e629c8e528ea314e472843fd87fa2ec2312c62516bd185e30b8b6c8e9f288c01c806705891d2e14d899312a11d264028a228e8b25844b5851e8e8712dc2538a2e8e43355c1808d588e3b322c39f8c8c8e37322c3a28c8c8203288c161810105891c5e36b81af057a0014157470b999608bc66446ff9932322c5398c8c8df7355c4188d58858f0b1c51146cf81722872363c7990ecd1ad630587668d5f288c165c2cb148a0b1a355c96712a51a8e26f86948d3f23544584695863a0f4c1b74693943e28944e0871b0e211a3e1eb83e909ee22ca2fcc4cd0bf20af2343c9cd139628c22ecc5d9143a0f5c05c465f93aa0974213465d944a147c51889cb1381196e4c989508cb30964228842a8caf17c427644b5896a050424346558b52200a329c66d0ce60a2a117c79d045e2882100ca21041e0802322c64f0d79190634186850515172e25d85ca8c7b0afc2d1463b8cfe19dc145433b8716362219cca1f0e2a2ac4388433390a22134145432d81b2294c06f4329873e0e6c51741f5916a2b44458400b865a18ec1948333069e2f9c19c800b170a07d45c68b97173d002e5cb833b17422ecc0058bc88c770534608432d9846308431d832d182518ee1a78be3084610e420ac14d181d0d3e20a863b07fa2ecc1a7833b174518ee5e383fd175e2e9c5e28bbb14b22ee21fec34f172e2e7a1a8c32f17110d3e19781f5171d0cbe1fe863b0c7a0d3c1a88639065d18f63128b608c77185c5b74639965e170c598463599ae001c66c46319a26001468a462d9b8e10146e246279c4a127c71344079cde0c84738435b9cee002473c433b83ea2e4c1ad861706762dca0fac4070c4e18940fa46278c2e2dc2312cb5b16ba020c50e414d980a05345108687180d188e68382791a09188650f89d10c761c3230fc4f71379185e5b4809716d5184e6a88d631aca355c6ac8d4b1516350a27cc64f0f2613e2308ca2513862714431851c8c030af417782ae8bff28944e886e1138517f613782a3049517ee32286c28bf31f0c40545f78e761ce426645e380020a5c129824a8bbf287c31d8a1f13a21dfc38945dd8e26287a130c8311445097e4c9881d0fb213941454249943e0984124870e84771b0412f823b057906c60d88a2e84bf1af412f86c08ba30c5c18782ae83c307940f08a2e870f0cc41c345cf92a62afc4ac45cd944a27d448289bc81fb0e3407e83928b9709dc21f45c98296124c0b945c591fa23fc145433d94460b2c19e842f084e041c2e245c7892200dc05d45c5818e0aba2dac779143a00ec05d45b389220abc01b80c28b5f123c21345ad88a2114c15745a192da25c412e82c28b3f226c44e82bc893f127c4b78a228b3b0444281459b88a60444215459988a6044421645978d2a05d4532816e8b2b09b422885938892297c221459191aa237c518458f90ca183445844f790ca13da016c02d1439163672a85291cad162e51087950de61db22c4c89711260af22c3c90f12a509164c582448b0b2424483828a8b0730f4629458191c222ea2bfc5e70e5d15f63ef8997103914b63d085eb0dee14b228fc9e90a3d08061008a208af708a406f45799c6e0c2471c457794da08022bac22701bd15c66cc83a31b3515be7038e091282250c15e456d8f421e9406c456b93d227cc285456794a203622b2cd751b09158e334899312a9155e6e882fd1ba5154e4c9895a8a9339642a44551845203622a2c5451445153e3e982bc862b0c547314549862a39822a3c6630c9613aa13fc9ef13ca28c2123c27f048d151640888048a7f27bc3cf8a108a7b0dac53e836c8a77264c4aa44559c0e115470445399c9a14247274537904a2a944114535912a28c218ace5d062a397a122c96d048914ce3f6881e8a631bec37c828a8a5f133c4de452d93ee193c394451990c2146228fc9f31461147637b86f50515091648289588487091412187328a37) (ReplayFast.packedGroup 6 0x35a11fc70d047e177249cc4d7127125f6511849300760b0a4bdc28b128618f24bcc7310e5e190c2f384cc92ef14a43d246478c8e1cc24bac90f069a190431e4973887e0e3432880970a2d25c613c8881071925be4c1895f12b1258e3ba895d8cca1dc20bcc17314b605e24abc25b073a0dba3a3c10111f205ca3a0c4cd0e8e1d0233ec67d0296115a4a4c45715721db24a3c9970c89250e33c86750515051e0a3828892830fe41e7423b903a207c140823a8cdf19bc335828a927b16a431e493b8cf6264c4a84939824a149c3c18823103e09e425e843e924b0b1453d82c88fa70af426687d310490ede49283b68f7f1efc3ed49378eea19c43b845f98bf2288a498c5e70e761ccc55a872e925714243b549298a561e92493c9d10ba524960418a1c924714242e94921920623e4040853c923300d42d6491784a2092a48ac02f027e1eea489c11102ed2436511803311dd242612a824a920f1e2c3b9876c9207065c0cd84de920304f40a1845691fb083c10c876c823f047c3e5416f82de298c0b848f9832e066c15748f187f20f3a477ca2304ba127416148ed8ce225b44a948eb844a083c09e82088d5719c435548e9944a273c47d85d282b300c40ac87ba91a7180c2b948d185560ab414448cf9202240c14548c98dc2287a3a0c50b0e8213321f2c3e51192288a465c5711b41230e51086650eea1dba3beca210cf2183c22b44dd889e143c2244321918e0c843be84dc913f28740608a4f0f8910ce2938123087d102e38b886b192e20441b98cab081618c44388c83086634e44098877193218d46b088190aca32bc6b88d7f083a10dc69d8d4f1ac635cc6c088871b2622346d0888f1b62225423688451bc60c546f784231bfe0d6c70785490c5a1d4244ec2af0b5a04642224843810202f241dcde91bf911a66ef8dbd08d120d66ce8daa906735ec6c548199ab635ba1f9c3f31a8d204e6998d468c6b34cc6a644338c6a10ca318c6350c6120466488ca68f6b324465647678b8e31ea38bcc6718f518e66338c80886310c4629414d829a30ba313cc17185d188e0a68c288c03305c614443d883e210c6ae441f87e620ec6a443f38c020fcc20f843d19f518063118d3487e718041f98835197d18063008833195118062f08819192517862e3881318f9171e2e3881118d1171e218863918a915e600087d9104a1fac3da4431882e10c461f4417829a105c615414d8812053460c455f803600642e38a1c8057003c00682bf00960a3c015407785ae01f40dc80768ab70c5c41b883d061e1802263c6d3034e1c5a262ca210cf21e6430387668987281c2f04237940e233a02bc23700ad11d626384c480ab131c02a43df8abe130a18dc55f063506d62ad81b4865f0cbc5d583df0c4e2f02204c32f081211d45d645398af214e2422c8450a71226e7028e149133380c70a48979c0a384a44ace031c25224e6f28df4911f37946f9488d9b6a185a445cd971b4d22266ca8da6910f365c6d2487d9b2a369243dcd751b0d21e66bb8d8490ef354c6b348759aaa359a439cd551ad121c62338d3e86e732cc1b9486f996a0dca436cc89193921ae6438c9c90d3322464f486798ba31ca429cc5f18e9002e0058c4a909b002c624432f909a0cbc5c5484d970e2e721adce6706b510e6732835a8847399c73544159cca39aa1a7c34f18650fae1a78c3080170d3c0058c3486a30fac60d434f909a105421c842306a20d3c5f2484d87d6307a424c3eb18390d6e734835a862b396c18a45399c9214e23a8ce450ea115e67118578908b38842bc46259c3e1892316ce1d0c49185e6e1861688db370423645579b7e155c3168dca8aaf155c6eb48439a8a20ee3118d3088cf340c23344379a0210da219ccff086520e667e84328c6333e420f4623887a20e43188cf70c463422318c6311a2d20e66908d2286e7331c1b9441d998a1072205ccc308151c2e660840a8c6b32f41f9443d906a10f431a8cbb0e16333231ac63519b520d66528833991e206663c881398ca20466288639987610c66138417829a3052204cbbf07bd0536313814d0862105c5ee8bbd081105360a68c088c4f2ea423acb8717310cde5908336880f2c7c19b435b88ea0d6c2038e7486b70d6c73e447588ea189c2038e728c4f0d6c73d45798af238d43138e2c8af315e471f46258c4a38cc3138e2a8c4b15e471e46178c2e18b46e746178aae376a236c46d0c5a3732236c5571bb111a6234862d1b9111a62ab8dd488cf119c23486231a2111a63188d1e88cf34846954437886e119c3118d0e88cf18c468e44379a4234a2219c433086e188c68644378c62346a219cd211a4d107e20f84330c46342a219c6311a31107e6908d2486e70dcc20f870b19a9107e31a8ce2883b11b420e870b19a5107631a8ce0881711a4205870b19a1102e31a8cde87e7119c1f9870b199d0fce31a8cdc87d70fac21b835117c2107a1f5c14d18190f7e1ef8433083a102c5ef43df829a302a19bc3f30c2e18941f5833707be18e2160c03d143902ee48186330dd618a205cca23143a00ec05d80b9058229342e8480f80021f643da45fb8d9217ea406c3211419202e4b68954901328843cc86b4900f27444ea825d085d17f600085fc82130bac0878108900b1ad4510465f93a2197a2cec4530b3914fe16b807d064601da026c049009a))) (q (q (ReplayFast.packedGroup 6 0x34bc4094b3d8c0a17b259dc9f70f492ce6071808b01b502163e380850f892cde18e83f5152d2cd661b8c39034e06bc1574b3388022cc604a838c89a709742694b2f9446097424682c2965b05c405881729657194432784429653039c0748a2e964f04643e54917863e09cc48b4115822a0aba592c79912c52c8e049853e964337dc44a8845062a37fc707862d0ea215245714b1f829205c2297ca2513ee14ba574c3d707d222e2204ca9b08112b9e2de893c8593288c3db8a8705912b961b28a8d06cd2966470860b11610ee61f28405077222e2311c2fb057914ae13187da8863395c2958e54866f2ba46128a1d066e2e5c3118583157210c24f5cae713d637746b28d731abe29624dfcae713d637744df488d93d62232234cddd13d611a22abc9eb0aad212657488488c6327bc318483993de20e221bc9ef086d21c64f7887087d72ba41f5435195d20d420a6cae515d205321a7cae9069d2c760058c5f18e5107e57489ef15ca107a1f9cae515d227bc1f9476795d22b943b345e195d22b942f0443d95ca2ba44f7843d1add2c6e5728ae90c452c665748ae50861105e5748ae5082d10265748ae508110cbe5748ae5065d102e6ee89ef15ce27ac20545c795d22b942e38c8090cf002c43348538016214a422cae7108914e657385388c4b2b9c312462d95ce18b2449cddd1125223e6ee888e88db27ac236461793d636dc30b4b179bba378258acddd1bc5030650e80e5006a0302239c473093e2552589c60510ca22c2262ca21098a1e6433d828b0c06115a0aac17100be05da0a8c15102aa0a22363c6c714411d660ad815d0511196e340865a8eab1d643aa82bc9623100406d80d90122012c1444b0f841e052c0b84b0d8f3219ec3b84b0b817e290c05e4b0990aa215c1454b07863a137c29e4b059aae156c6ac4b03929e1da2580c5c1132e207227fc6f309fd2bfe14b829d05112bf651286f313f21e9257dc6f312ed2be6510814504012bde4fb864f0e612bd61eb853c947735e42b88a3a840b2884113820495e72884107814b05292bc646088b28b4b16c42d2863c91372b9c7008a4d113614e43168ac1862a1d442a48ae28e571cac560872895df1e543788a348dc71b8c50f4aed87ea0c741c64aeb92ca2562426c775143d002e574884d0016067c612400b87d6002a574cbd902262f6a573c9931c5d2b9619b8a1c93d727ac50e4ae39cda0d6a570c6050bd615ca56fca21045227c256dc07300e202f2568c14915212b3e51289f7120a1342566c14b159712b42434ac787ae23c255fc6090b7624f255eca1d041e00bc3e34ab98da2304a55bc4ad087d2ad632186d30d890d2e0a48a8280830d2c1a187c6805b010401687ba897b12f4257895495630f741f38a2e9227065c4894aaf87ca0f5c38a4aad9452255c1574aa793ee24144e34aa5851618ec5504aa3880a23741cb4aa18c1216ec31e4a9f897a12bc4ac4a9d84da0e743ee4a9b977603ac5dc4a99943a114c22885ad092200b444f4a9787ae0f3a54ac27707ea0e5a549c6050c120a2a270c28b0b0a19342704a9180962a0a547c8fb138d2a26512885b15012a0e01787ba950328944fc876a934b27e429483968bcf179c4d24a7b944621044af87d494ef12bc2434a7592da146a406c9691019074622281d1089109c612a8270931f264c2e0881c84e309c41254249943e09244c74a71812601da537c5ad09f9299604389c494bf2884107814b0405297606782ae874f1b2432183a694b335c44dfcd831b2226fa52ac9f70c8d27864f087d4811f023c03b4a4d88aa383a523c29d052e281a3dcc7b90fb529166fd8e0c9483046c22984fc947f26e4287844a946f26e4278c50509e1176e50f873b0bb628da51ec5070ad128ee6be8a399b1a367a51bca1f0e1e2abc388457f899a17dc2bf4a358bd61ca2197cb97065d101e04088f8866f101c01e8336946734dc6a54a2d827a289a3f0c0bd0f8e1f8402e82ae9457253c2e94a2981020e8429e419f986e067c61c43af9b320ebc6cd4a27855e23e401a8178935b20bc4d64a1b88862a042234a19812a035a50bc5290ed528566318c6a84eb190c36282750e65284e321873104ea1b12508c5bf069928364878a0c926719444998279089d167e6cc859f1b35283e139843e941b1ef43ed4a0b843e08b44dc444f8a1e113c2214a09854e0a841444a07836e06e41444a05843e080a501c0890159280640f8acd104127fe2db881e93e32884107813d0405158e4b6856293df33cc1318cf493db095414449eb9b720fa46dd49b9889e26e24f2cc8b0eaa32324f1c4910f8926fe44588cb111a36c4447846d137d275e39b89d693c32a843e746478e72191a4efc0830f8d2776314828a93b709cc2c949d98452035a4ebc73d146127566c88da0938b01e43e44915809e2452095c12b145d270e26682bd0fa31f4441249bf912a378c4df89c19bde37fc70743b5876a0aba4dfc8450c5a0c543a884150a9210e24dec9910f5526ee4b48a309373113451749b78e760af24dac22b145d26c63318667051526be6358c7e935b26b456685b9132620823a4c74915961ec24d6c5b91326207a4d4c8fd0bb1269639d872e93471134254844693431cec2f4872e933f28840ff8a650409169e2d3863c933b190c4c7c7390e6117b62f68572930f1a04100497f844e) (ReplayFast.packedGroup 6 0x8ee470823a988b02545c84c3f943a00d444f4c3d8c9202ea5c5c993171527064f78c7110d2320c1b98a151381112e092844a80ff0e5c03f838c987714a43d743cf87a60c741e74c35863a0c9445944e7944a213c2734c33944a216c3d24be180762c3a47fc1cb038617045f0463391fe18ca50acc990dfe1c7450a4c3180a20cb22fcca250de627cc3b545ab944613342fc85ab0bc52ece4e88a1e942716e45d9427584ea2aa45094c2f9aae20f46ac4c2b992e318438b4c29918222e2613c6db1691308e5498b7c9843044c2134c1f943e175c376870c8d9b16e436686c0983b0f94460897c9837183c1d64b258dd22c9255bcab7095a02be0578448818f031c2174c1984321c32322c5bb0c89305e3288ab696db04945b64c158112292a608c8c10e29303e10c876e981b1dcc3c4876e9817257c4c2895a98131bac376828a980f1dcc3c48770980b19343144aa78dc22a9a601c3250f49300628487ae97ff02541fc838c90db289447d886c8057052401549ef9972086465b434f93de0d3c5358c2c869f0d3c6224a6b986e30e45358c2497fb35b41928d6a97f714243d74bf989be0e525adc3d716b511fe50e847f0511099e133824a97ef020405b809f06d92fd6511848d04a60b0a5f9c8f3131a25944ad4a91829e2a42303ca1d07c600ec36746038c06181c1454bf1833a06645174abb92b22aec4a8469d87f20d5a34cc6990d3a1c325f7cbbd16e12fb660986271882310c0cf8c250c012fae510820f0aef28842bb820297d31e8c46f8be793f61eaa5f2c9f70dc2274454743338f7a0ccc3ed464793ee1b8432389b70e612f8e0e28b7714492f8631d86bc97bf08bc112872e9123264c28d4535912214d2322c7a10c892f76706862490db213c4364bdb90b623744584a739abe1c8459f486d939e224a434c86d10d2322c6468c8314e631da5ecc325063a22c258ac8c1109e22ea449ca250ba62b243cf488f8c06181c1a6405f885605dc0b8805f0b59223644688928c2f185c44948398c2e223a385c70b10710fae1f58c4493df0d3c6234893962a224a233cb151be110de21b89ef08ce35025ebc4371a792f5621b8d3a88db36cc2364219843228725e9cb69144208a410147c1838a1f025e8c1c1037a2e325d5c90f0a551b2600f86c896bb26344828a74864f28943718b3a84df0a8c137828884e30a841938270957f14245ae46678cce2afa27fc4ff1441032e01180cb113d261e33d898692e314a44b84907920e28820acc29f02b12cf6139890889c3072c270491780922eaa165c2cb14451d2614c89168c47217459e45fd906e174441e86228bcb0c7c12a85fc8bab1b7c2ea85e50ae5178e3a48a2286630cc413985e29293252451046e58dca18bc3358628924b249451146279092189a5e7c31d07ea09dc1ca4843908628725e6c08901b52f2e18e8a94979308bc113872a978f27d43cf4bc593a61daa5e1c9f90ed52f0637485d2977f092c1444bbd9b6211b2274ca25122213a25ddc5c10d7902fe02787ba8063287401880be9773289442589d3176f1b845404bb584e20a22319c6330c512ece36686c2976301242bd43fb87f60f3a270c1c3037e1b742704a4981b6292406e4baf911a223a5d6cd2f1a6d2eae09f8a829753105c58c8583033e3092525c0db1496037a58bcd9f0aaf2c5c6d685568ddf1bbc22b455180a215421c2c3851b111bbe37886ef05152e9647088b097470bb46a147c18b8a1f043ed418d831a05fc06d4ba18df6288a545cd571516356241acdeb113511a641a846886ff0dfc6c44b9f8f261dba5cec8e10b82207a5cdc60f0c1a16123e8c8d90fa12e6624f8958972b1cbc559872c9727114c08e8a1a9723089c06d4b8f828a05241444b0b961628725c6c98d171718ec4a84b89937203d407d85ac970f04141574ae398ee1c7463f8c94881328745cb8408938321c46578877083a159421b887d1a7622346a7888f1ac622546b988451b020c546c88ae31b4215246d8875108da18b458a89c094070d343ed46c98922280a07fc43f01fe111a362c6c90c861b1242cc85910ba0a2a3a6c85d0bde15ca38dcc8b191a1c6c3a68a3082bb0574006829f00622dea5c1c03105852e06510828b0a62183422b43fd81ce03a41fe849096ff182c5be46ff99361bfc63b8c7e96fb216c46e88b084df09bc18f890895e3213c578425184a20b325bdc7bb05112de620288e106ad2dde370852e8eab322c3aa8c8c96eb083c0b9406180c2019405b4b7381221f223a7c1010e9e0aba5b8cb151bdd2dbe13b87dc94f329e41b54b6d895e10fa5b5c4af088d2da6307860d05152d9e12d8b6096cb0f94460836a8cdf2884307866e96c709e43ee4a7f872629fc1c84b6186de293c1b44b5f84b60aba5aec25d07c60dba337c1c1037a19bc5104b5b87ca22ca5acc0450acd020e0418a1c96af124c5ab477d8efa2882337c7750cde1da21d5c00307560aba5abc03b02e113e604b809509f10b2e081810505950cf6511825d06792d564e889c696a7288c1f1897c835b06a40d6832896a3263453a4b4f92da256a5a4cb49144118863108a1e8efb1e4c3be4b4d80c601740ba4b4b81ca28725a4c79311851de650e8779006a1f125a3c11302e92d163ba877902e5188637486209687183c27b4b4196720d5c07e82ae967f350c6af8d610df6)) (q (ReplayFast.packedGroup 6 0x22e4202835701ae008c1078a1c80472884113809500020a545038023165a137c1c782790fb61fac199406f8b1a31dc48785cf127628844c98abb0f7600a4015806f12ca11546f386fb1b52304c1a8834f170a2e9c1978bed18b6214c65188631ada385c6c48a8d121e173c49d8a2113262aec3dd8029005601bc5c28ba7065e2fb46098ca3102a0d441a78c5b10a631dc46f896912be235438d886b06e636242c6896508aa379c37d8da910c635b470b87bd0ff235e4696857110e2287c63086e118de313c6418c57142a31ac6578ae3083a32ac5ea870b10ea34dc2b2861310fa35cc5d78d811b2236845de8b711642390240ac815143e1b842734815838a07044318a03102a350c46a88df12ca257c4b48da9143e15c46bc8ca318260d441a78b85174e0cbc5f68c5b10a631dc38d886b06e636246f386fb10c635b43708c4f18ae31c46418a15195e107421b88770aca21f45d7845519462e145d3832f17da1b846278c5718ee304c1a8834f18b631c46418a15195e107443185711af236242c68de70df635b470b8c6118d62b8c655870b17ae353c6b18d731b0236446d08bbd16e22c847204a8d91721ff44608a1d172e34b46bc8a9b0ae2287c63086e10e3a31bc627886b1906315c5d48373193231ac38b8871195e2b8c3da841d0e162f5469b88750c2615946b9887d1b022ebc6c88da1177a2dc45908e4094e7167443c491b812a350c5d18b330d2b2a341c744319442089c1078295143e1b8c27344258fae13ec3fb87da80df257c4b28969093e218c48780011326203c3ec87f70fd622e427d840511be235450f8b9900de089c04a80d70b8610944108a8d05da0e3a212c5c3104209dc0258045084a022c63d44258b3a0d5c5fc406f8dc227dc4eb8af7138e1e34343402b8d2a025448785cf0cb624ec510899315761eec01486951a5e328c6098351069e2e145d3832f17da316c4298c6118de21a41b98871143e089c2188a231b52127c4318d6d0002246c3718a07189e1f9c2738033005639042e98c571bce35e46a1850918d6115412e8c850dfe1094657841d17aa353c4398565144609746bc890f12762884019802b1c2e287410783e30172278c47787b71ab2009c0828d6301ae366455f8d73080a0dfc43e8d810a6e36445d787d900dd1e7e3cf87a4923728841138295041e287243cc4df153a0e4c04582ae8d4718d453946958b1a31dc69780291b52264c4878abb18260d441a7893b0f762e145d3832f17da316c4298ca310c635b40e081c51c2e39044498a1f18c21b8438e8b7713a627446378c4f0f4a21ac6bc8de71906315c4fc837308aa28546358d8910e232bc5718571083a32ac5ea870b1a6e3544309887306eb35cc43c8d8110fa36445d7806f9b422fbc59040298f76243c2e78993157624ec32d806f093e2d34431890f143e323c48780290dc2139a014c3f904c6288c24f8a2110c6243c1e980291126142448d869506ea10943518039186a1eda014c90f14460f4c18e83f910c600045cc86e100fe0e5c1c687e7073602440148bab051130d602d806501b91096088845308492eae57f890c969b288c431890f000207040e28a030fae2d34019829d07a623ba5a6ca21143e2e641fc8279063a2d8c03f838d07360244449828913a200a24f7c10f084d01be487893b0b9e264c55d865b00dd0cce2e1804b104101661b3809b06dd00a6007810f18f20ccc28181550422282c06c8059005205d2450c12302111c2e4f7870a8c6327bc318441d93de1072437c9ef10dd0dce4f78372883f27bc20f43f393de0fca21ec9ef0879102e4f7840a866731e4144810f169901be4b2849f1922236445688a1144228741078863121e00040e081cb00de287448783d7190d01be1998bab16b6320461a826d1452278c01a802f18e631e40378b72992328741eb8965093e218c4878c91143e323a648ca2110c6000464387db0fd63224640406f8dc6248c0378366991f27e437087a4991309dc29b4c879442218c000827919030fe450e820f063a32045cc8a1e990328741c68a9d13c600d4017807f18f7024463c4c73805e00d4040807d18f1278e50e8b2d13c52e664bb8ac518f51e7e562879e8f77320443187bb155e28723ddc90f1276173c3dd849f1442000450e820f006a00ec0178a2312ca2e6400e801f0922210a5ccca1d18f20c8c03e853d0b3a137a3ddc5c111c2243c2e7849f13262aec49d8a210cb6218c0008b990e2a28741078b750f8e02140b88b2d113e018c03e82af18e614cc135810f0b5a096c14484df051a0b7c16a87ba9903243c50f86e109cd31f615784df04ae0db263dc5290f3d31e6144810f18cd31ce51182570f6e02e417c8b9c98d3149c04683909733243c2e7849f13262aec49d8a210cb628745cc820f0f8e021403e8a1d041e17044708863038207144c9817102e62cb403182af18d2043c2d6825b18e61fac4188a0304f20e741464c7380022e741358a0916f60b7c26f828c98d3288c3a78257052202e440f4b99943a083c0008c3f16161f14421807d007600bc5118289173225940878c678b5a140a2b9c0830ae61bb450f4c65838624445c54c5f863e092e132824a98ab264c31d895a98a70f8c50e4c51920a262c4ac4c4b87260e44202827910493126510822503fd311e02487ba880f0dbc1b58257080d) (ReplayFast.packedGroup 6 0x2ea64e98a1e970b1b844fb876a940b043c5874751822605da105ca21041628122a4c7510a912c862e1805288132e1420449c193822e145d44a8d951a2c824f5cbfd151a27aa19bcb8513820cda4dfca8d137d20665fe881890f72ff443d456597fa15920a6cb8502990fce5c289c107e51d9e5c289c10ecd17865c289c10bc12c6e5c28b1a96332e144e08b18882f2e1420b432f970a0cba2c1c9c10b05171e4e08b850b8d219e4e08866801727040058c5d18e90c5654683148a932a342a44c6797fa35c262cc9c118b1315e4e08c56988f2ff46b94c218cf6259447d85528e231334500433986721c424dbc739136d1f2e08787ca8e231c443898509184100ce0198c4692fb044c386413391ca263a08bc1170f9504ae215812b084e04cc215443d94460f644be441f93822ff45c2841f10322c7421e4ac1951a14e45604c65992e318c38b4c5b944a213c4744c4f8a4e2db2626c99b095e254261ac8e1116930be2908bf08ea724143a945b18b82264c36045a78b62169a615c7b50e152fe601d8ba497df28944e88bc09757101446e838e974b043c5d1c49d02e12e66192884f06d92e0e4b288fb12a52dde139839096bf1e5436d8936969b027c0328b868217046408587ca9667288c24e87b6966328944278bc4963f1bcc5124b1d9516350a546ce550a52395a429c9c118b2214a37fcc850dfd295e51289050f5d280e512850912462b743b5411f821e047a4e0cc4d0dc6313a48dc5bf1401226e03182ae906b2dc46ff481585820b0a3fcc3e317051ef633d8752829f0f8c3de4147829e051a3fbc8130fd7204431847db81260c8c03b47bd806e0b323ddc39514ae0e5a3c2ca21044e267a3aaca1d01020f8c585474f91c626f238dcb85174e2a6c20b46a1970a102234acc6d18fe30aa2facbd51a9d130e26185f48cb70a24049838c8b1b00bc58f451d93a61b8450b44c18a3a285a218c03d00761f3a212c2af04b613ba205ca1d01ca30fa1bac52716610c6e0328c3e85db2d7c26f82ed055d0c661d0808b0dcd0bb62d6828c856b288437487848567044c3d641b59aae17446ac40c1812a00a2015cd630c26355c6ac8c2f1a6e20dc3aa80238e163254655400193262aec6098351069e254433f8001004614746278c5910a631dc5c5886505ae1a0449d8ca31442173c24f858d17fa385c5c281b50c0a28745cb8409174e083c5f68a9b1752315c6368c71190a1bfc63f886910de32bc20e843712ee39042e987a50a1227dc6fb80c10056274c50f402b9af215c418e8da905660c7c50e849f007600bc511828912ca043c213833f00550ace5968173113e038c24882b518ee16345fe8d891c2e1bec4b28de708aa287c630871d15c61c5c15942b5944634bc1f18257143e31843a780b90f6e1c744e882d51ab2041c6f38d431c0e102a060ca1d041e127c0608a1d041e304c1a8834f10a6127c2c68d891c2e10141fc8401077236a445c8d43056a2ff437d89650ffa23046f38d2d1af211542b889c0856b288c01d8a9d13c503060608a1d041e00ec54e83e313c503065118965143a030401a8a7281832a7459680c113c50ace3da88110e1618c45eb8d3910ea184c1ba40c1943a293c0608878836b264c4a8867f00022e2c3408abb1276173c6328a21143a083c28e8865093e25dc0da8a1f09cd06d634781b510ca25dc50e82d7093e2594491802b0222043c1598035005e06cc55642b38f8a1f1c0b980850ae6018c157809709be2ab41368bd9080a0e3a0daca2300761f143e38b2d02e602142b98063055e025c26f8a9d04da0c741c78405116106ce18f8288805728740aa8c6701c6210a011c0011326254433f893b0d022aec50f8c091716173c24f88650046025449483f9063a03f41c98a21044e287c50e820f07ae0a5449189e30ba600d401789d109be281c0888255084d008e49d80011716264c55d89510d02219433f8a21044e287c604802318c2304c1a8834f189e31646378929170a328c2e7849f0b1a36246328e171b5228745cb8409041e2a6c5f68577052a315c72085d30f4a31ac4e88c850dfe379c657841d00de2e9c15a8ba9080a05fc20083b90c7222e40158d4306a20d3c58e8c5918de21a41b984370ae235e45fe86fb0a661ff443b86ad0d4234b42b28c2518722f5443e85e11a9e2ebc64b8d63195635cc3858d811a6e36446a58da11abe2ef46b88b7114760acc44d402b944600ac01d825d0a6e207c3e28b2d02e6278c3db82790d5a1a8407280e7020e0c340d981b5098212fc0e9892f08810ad604a802904f2304c1a8834f163a3164637886906e610245f68c5718d6321437f8caf083a10dc50e8a9b172e15c46bc8bfd1b122e9c06b8ba90b86246c1768639104200ac37d882f0fea20a443b87551a5a159464a8bd510fa32ac6a78baf0e16358c69b8d731a9636046af8d911ae2368451d8bbd0aae2dc441a42b38aae37aa037ca93174900ae50e8a2307c600ec12e8b2d017100a634a838c804710c450e40019326243c43185cf12762aec32d8a21093e1eec014802b084a01bc11380950a4e008c4878863084a149c04a8a21044e127c00081c1038a0f943f687f70ffa2874501820f04f20a5450381b9036e00bc0b980850f8a278c1598063113d0ace2d680e9073a096c1c7828d019a1004097831916f60c6c15a82b28047)))) (q (q (ReplayFast.packedGroup 6 0xf6c1fd41af9a86352c6af8c671b06364444588cb10722a345b8846d1972206440983f31a5a30dc61c83d9007612740d780850f8e0d8c2774b4d95b616b216ecd8913d6352c31a8d431a5a0b9c16e803b093a0f8c16647f798ca0f2c6098351069e214c62c8c6118de21a46518373143e1c7463b8c83193232bc20e843708122fb462b8c6b15c632ac3858bd7137e1bec43a8b97143a288451286e118ca23a422a8de71a2624444878543170a14747208d891c2e0e946a18d4f1ac6311c43d87f7143a083c37088e9093a0f6401d859b0f8a0f641e683a905991fde6968d371a96357c6338d831b22222c4658cf510722e9c5468a9b16e227043fb846c8da7083c09e841f8b2a289a1d4cb4d197e12421d2cc1306a20d3c4298c5918de21a41b98c83193232bc20e843717ae1bec43a84551bce362470b827709760fd454a807f184a34ac3008d2d1a6e184c623887b074a160c38b88110c6218d468b8c671b06364444588cb19ea20e45d38a8d15362dc420f86d2874b30dc61c8b3503560e941d487429a5712741ec803b0522166c694c479059932fe13687dc98cb26fc6098351069e214c62c8c6118de21a46518373143e1c7463b8c83193232bc20e8437170a37dc7208e171b5230444368ba71bce0cbc22a8a1d172e2fb454d8c5713821c5c6328811195618c43858d3917ae184c6a88c4710e621ec65f8c671a2e352c31a8d431a5a0b9c16e849d00760f8c16649bf98c2328c50f8a250a3a28845118d29137e287410783d900761f14042886d093a2ccc2cd8ce9169a0194157829d0cb209b4087838707f20e5a684ca23093a083c6748bf915fd26fe38e8c1306a20d3c62c8c6f18ee320c64c8caf083a34bc5ea885310d20dcc21b8b851bee28943708e411b12385c6d4886d1bce139c2748455121e28745cb840917da315c6358ae319561c2c69b86131aa2311c439887b1a1226fa694cca3143e318469583cb0e3a304c1a8834f18b231bc63b8c83193232bc20e8d2f17aa214c4348373086e2e146fb8a250dc2274c7208e171b5221b42e98de709d2243c22a8d289a57288c5128a1f0dc214746518a2118c234ac474849d0b36287410783d9007633a43e280850f6e0f045a68065072e34c613682ae9a571c746098351069e31646378c7719063264657841d1a5e2f54429886906e610dc5c28df7144a1b844e98e411c2e36a443685d31bce13a448784551a5328745cb840917da315c6358ae319561c2c69b86131aa2311c439887b197e342663386a300de18c45d38811153634224f2c9e51609349e470898e91ff1e8447f4d258b360aba691cb4d189534765118a1d0076127468e8b2d0d02165c2cd4d219c86346a68fc8fb15d534765ce871507ca02e268dcde708aa32fa68cc42f14b610a245ec8bd11aa22e2104c2290411047e09d811e8257039c074812b0921345e37d8d5e9a2b142c40f4d138ba6274c5124b85944a274c5c24d11936e1cc2687c07d16e5343604a823101ad03de07b8b329a1701a43e346b58f2a1ad210ac199042920de2338dfe8da732e4236430f9abe355c5118c130d46357c3188d59102220dc18786d30bc11fde38b87f7197134264e087169a0f18ec580c7d916011a8e69786a31445341613c8028825704440954d03841e2e8a59fcc6715162cfa680c02f143933fe6a58ce299fb2da45784cfb805e0a2267cc96519ee183430785c512b133de46088b291ff192447f4cd387f2334a67ac8e115262c52679c31d06521b9a5d1c03b174533c607c8b8899df0a9c5684ced995e107232dc149028a196a675c67b0b2d33a6511803b1921339e47d800099bf01fc5c3c067170d31066208c5695af337c161459792aa2b5c4a841a7834e165a672c1451141196e1c3865a898f131c61c46df8bae1b7a671cd5f18cd338601d8b7499bf0b443db4cdd944e124465b4cdb91822da44594cd985ba0b9c357407580ea028453f4cd7880a0f1445c4cd591821c523d9c03d00761eca36fc6df15c10be617c828c99a702441c64cd18b0631b2667c5830e2d1fde3fb8818999b1c5c3f54ccb9abe319c6be4cc984fe271a369cc3718722cd417786d298cb31b463b8ae318fe319265fcd891b0632fa663cd8d162d3316655870a9987160c6368c7e99830e5c03f8114997f364444588cb175e2ef444a8b711bfe383c3168ac0997b02543c04cbb810e0e52479c8f315d527ee04880d6937b27ec4de43a78f260e9a5a9c47b16a628723e8c8370fa132e66bf8d8d0ae2367a10ac21502e532de0458a4882b301240ac4cb58c060a2c2de863c996724143388b4e954f274c5534cad9652292a654c09501ad329e117845681ef101446c80db09222d3407b4ca58b860cb207bc0f7071d327e5b488b2993b12445254c9b918222ea363c7990d8e2b0c22d4c9390262062648ca2307b20b0a646ca2513ee2ea43b54bc1944a274c5e044b189622f72645cc8b0e7e32324e4ca210ce21ba43b447cd93921daa3dcc7cd0f71323e324862892fb10bc215850912f9321e3c9877099032ca41964bfd984a2ff263dc6e1143d18ce33b86490c652ff658d8bfc98eb16fc31e459f912a2dc42cf4c738c4a2b0262ec96512b52ff62c18ab913812f762c888ba8b3f37fc6f58e0f1bf62f7456043ab9b32366c1d783ab0b3d1b4e36986d705791b1655a86c502ed) (q (ReplayFast.packedGroup 6 0x33dc3b2860d0c1e25441a68a2480ab014c293802b143e025411380551446127450e803b14b228945e084e9121e2da42cd81f507c603da02ac99b19d5014e0158c1306a20d3c4298c5918c231bc4348a1f133631dc38e86db190632644378a1d172e10245f68c5718d62b8c658841d086e014c0948ca119561c2c5eb805519ee33e43058de7174e2a6c4e08717102218c469c86131aa2311c439887b00be304c3058a9b174e270438b88110c6234e422a860f0c1a36a44cd8e170cf625445cd834d1bee390c54582dc80bf350c37d8d4b1abe319c02f405598260d441a78c5918c231bc63b8c83143e1c7464c802b08122fb462b8c6b15c632c420e8129194232ac3858bd710a621a44378437172e287436d8d2f1a6e184c6a88c4710e621ec02a8a59174e2a6c4e08717102218c43518c6700bd01564cd80548253014c6098351069e214c62c8c6118de21a463b8c83143e1c7464c886f005610245f68c5718d62b8c658841d086e2e5c50e86db1b5236244cd8e17041e04a46f38455025a350c52c88bd174e2a6c4e087170f6a1c2c5eb8d4f10e604d467b86fb18521d943af860d0c1e358c46f895512a216141a68c47093e25a44af859b1bee390c43d89d713d60ce43898d4b022634dc2158d2d08a200ec24b413598260d441a7885318b23184637886918ee320c50f871d193221bc015840917da315c6358ae31962107421b8b97143a04b452c8a9b174e270438b87b50e162f5c6a18d4f10e604a422a8de7041e014c6d48d891c2e288c697849d1a6e184c6a58c4710f639045c28df70b360f8c4f580b91ab104b60158a1d133619ec49d8955093e336467b860d0c1e0d34512412b841e05145fc41298056266c33d859680a700ac0298cf70c1e18344cd867b12a20d34512405398260d441a78c5918c231bc63b8c83143e1c7464c802b08122fb462b8c6b15c632c420e8053194232ac3858bd710a621a44378437172e287436d8d2f1a6e184c6a88c4710e621ec094802b13360152094ca59174e2a6c4e08717102218c43518c6700bf36a470b867b0f261df449d8457173618346fb834d1a41015633d859680a700ac0fb81fd03da287c50e86db133619ec0298cf7118233e44aa860b0ebe335c45c849f12d2257c59c805f02261c4c39b873d0b21014e6098351069e31646308c6f18ee320c50f871d193200ac2048bed18ae31ac5718cb1083a34bc5ea8a1d144600ec3c9867b03fa07b4429886910de10dc5cb8da91b12266c70b80531bce115424e8179165a061455a83ab14b233645828ba71a8621dc54d89c11a9e1c5c6b187b5188e1c2c43d8d3710fa352c5d78d5f18ce360c6c88da1177a2dc47208b851519014e33d899b0b2d00ae0d78a1d00a600ac1fc8beb144205140a4838700aa09cc5388b8e80ab05140a4838706e900ae4cd8a1f0056014c1d284e9143a06bc5128055144103c638e8c9480ab150c0b18527078a0f2c000890f19ea0254113837501b61b9c07e843501d2039c0958d1902520192029c02b1442287410781af0a4e28944cd8c111182347c45c8095044e101406b80db16720d5c07480e70b5a3464078816300a612a409e82070f0201945038273071d014e2e1820f1336058c0a985590ac2015423a805302c609dc2538065071d014e02984bf029200bc096817881e3149c5108577133e1a040a48a0712a209cc48281d3088501960a98135145d00ae50e8a23144206bc4cd802b01e200ac5108a1d041e288c01d83d9010a1f140d78527143e266c0328a23144a165c24e82e680cb0cc424e8b3319d201941e383c1072e196c1368d2481e32fac3408955093e33a4523878480572874511803b1442083c0d78527144a266c0788a251b52328c6098351069e31646308c6f08122fb462b8c6b0dfe32bc20e8d2f17aa2874511803b10a621a41b984371442083c5cb81af1c82287c70b83bb174e02541138a9b138218e424e82c71a86339c0008d4f120a21cc015859b1bee311c43d8d1b18ce057c61b8173027a30942f08c9719561c2c69b8d4b061e27946af40f181e22874511803b035e28841dd8227093a0b1a078cce71a3a15dc340814908e6025411382050b36281c13982cb07721f141618b33017203c469142cb871a0e3c06d80f1059612420afc163133604b40c287e5097e0f7c2ae855902be054c04284ee858f0ecc16d82e5058d0eee50e8a21041e266c68e8a2300761c541f2849d15ad0e9651288fb15d50e5e511849d19d2291c1ec803b1666083c6848b75165a024c5328b870dcd0bd613c83d085cf1a04511820f00760f646748b75165a1edc1e383c105ce19fc3e0827919be0e5a173c8fb11d21bb45c541af943e318463b89bf0fee28742048ca317da315c6358ae319561c2c43684551bce1c746098351069e31646378c83193232bc20e8bd71442083c5cb885310d20dcc21b8b851bee2894370851d1c82362470b84e709d2243c37d8cf510ea2e9c56f8a9b184a0cdc38b88110c6234e43098d51188e21ec16e8da9035e33d470b8ca31bee28745cb8de708aa1bec5d38a9b15be0cdc38b88110c6234e46098351069e31646378c83193232bc20e8bd71aa2214c4348373086e21d43098c4710f60b746d483f91442083c20482f519de0b9c1dd838715f2029450d845108a612443e280dd006a2d32173c2e7074a) (ReplayFast.packedGroup 6 0x28741f1808480e3026c038839282a31b7464740bf82a202fa53cc8b5143a02045b2436994f20da2642cc6b190a2852050c8d90fbe207204cc0a101320da2646c28b152624f2643c31f04e61f7263dc3a10116038c056437184ba0dc2633c5270731319624f896d02ed171e1488b83144503c63508849185a310463685c701e2287a62fc273189d0dd6139837498b3289442785d287f70f5c1fd4c5792ce254a625c19b0269311e437841c9887038c65b4c3d822608fa58dcba715362c6a40ccd2d10311efe3ec87be9857289427b85d28c33025c30c80d6967728943798b3a984f288c1e98b2e983b1bcc3d24c19864a0c7438a489b82f22cb444d45cd944a216c2e64c158dc61ba410045518de61542608c325073a2d825fcc4df16c12fde1c98405103928f624d8a3c97db150c2a68a2e97d3127c2478c5097c728841138a07133d2b362478acc9083275c420835e88c7182c173445f8b5a09ac224442788be118c59440c7818e109a5cdc4cf180927664ec8b9a8aa301442a880f701b10b9e3ca82e696bf182c5af4bdd8aca21f24dac14111f2065210ec21d13692f3651286e909cd2f0e51286f317852f160ab8555090d2efe51286e91789195632a8a22975308bc6074b9b81ee035a5c2c8e103e92dae157847914f7011c17b4a459bee115452249e194f6275a230c9e114450c26230830895f301441188af896b31e1c3b74b5381d2103a5a6c11b16d52cf608d81948b4b16941454b2581c63052582c11b08a6286a57cc401195121be6308c6b10de287a575c60b18692b5e3b58add0ba52b060718bcc95571da4555876e956b325420e4aa9921e0eea408cbd510212a3e2e1881c951700ec1ec87c494e317c43974a55944a1bcc4fb8a56948728745cb871a809b287c02684af144a2ee4427802a9473006400b801b144d28366b186b493d7287c3b389ea93fb1bec69749eb8e3a1faa4acc179168e306246dc84f144920666a186fb19251fde3c982190edd1eae2df85a30fe6207a3d1c75f12f50136026884f14491b266358ae28d2b236c4fe87a30f55175e24f846b92b2255433f834c809b01345dc8a1e809b00ac23b802b1b1212b42eb847b08d62d4c0268a1d063a0f5c4a0404d8df6350c6098351184a30b435086010cb631dc1a78c71190628540058869194633b421b8877144228741078e41144a36a4608886d174e297c63d8de715360cdc1178c8d08aa2ea434a8df70ed6224c5158cc5009a2f5c6a78d630d6a1fdc69c8d4b19c61a8c6c8888911962ebc5de889516e237fc7078ac10c4a38346fd8deb0aae32e440c88131a5a00ec09587490d911fde63b87f68baf00ac512847b16a628745d48893121e244466d831d152e30745b484051175013610782bf0b1a0d2c1a68113143e01342eb89e58e3e1c3a4eec3370e2d26fe04886e686b71ddc3b74315862a0d6a4dec0e509dd0b2e30582ca8daf022c06e45b794aa16da35fc6d70d7d26764898a26933300bc5ba4931883a10da3e9c2790fbe2ffa0d1c1a3055d16de49885b68b03182c2c045b7899a1f4c2db84d691d3367c23640538f32014a45bca2102962faa445cbd71a9d1cce32187390e6521ee26689c30b722802438c94313b91c4e36d89b70e2521be31c80f0907b16e441e8a00887b2cb4157443994460a6c21e4415882a10e242aca210f820b82399c73315522672429cae319890826107813d0411214619786009023353c400cd630d251fe601d83d90f8d1fde50f8c610e3a33323f2cd2d0e491f063068b69128630f23dac09101b91e065948b0a8e9f364c6d0473d808616b239bc917177d1c9e04a8a48835730dc0d58c388e4b18d437d8ce28e17237430588b6898f131c61b46df93f22a3a364c4830511101e1f1840682bb2fdc50e400f8022003c0ae443790de10da1b9c373086d1b1e437887088470dcc4384315862a108a20ac31508291ad6623887a8d47311c6c14693988e36021f5c3eb18b10d3e1a78c58883b32c420e465b9886315a319ca7f189507060e08be285c30b8451046318f4626f2309c6b5144117863638a208b0b262c65945838ff2288a2b0c60b164915761d08527063a0fd40468277073115664cc8be88a3b007436444bf8282123c53b449790a21b7a23ac6dd0c6510d63d4874e849b093462f4409984e28821f9c85514190f7e18f8b3c87b700d4072819b008601b21e8c0d712fe329a1ddc64112a90eae33d82e0874b2ca406d439781ca2d621bdc219041e1da2019c29d00650d5e09f813b051100ce09f803286733284662430f8f260b9e36d877085c31e4c36d845685bb325461542cb91ba326a163c80112a90b0e32580ba83bb0774656420585c20b9406b41af8b0618e20bac8c11171014e2dd86bc8057014c0158a25143e2f0437489d30ed62444487899b0cf625544af89690cf61ba44f488c116d2321c3b98bdc82c728e4236415f8816137a0a9c5ad088504d60bb8a4302e904b65f68c568253358463340539446014c0158a1f144a2f044e986e9142e23ec24e859b143a0f6401d8ce90f6e19ec50e8a2307b2287c51286e902520f241d441298b6a2c2c02f80830d25017e50e803b0b6a017a07bc22f0edd017e3e2820f0edd01562488a4880a70154029802b143e1b6c5128bc109d22cc448787270e4a2da41bd864108ad0156015899b00aa))) (q (q (ReplayFast.packedGroup 6 0x239c004492994460a6c613490d94460a7c4864915925213dc51248f78a1230aa468c111032e04d2466ca2516122f02441c27708650f0e13b83c290e3007400b832509be29fa426c4ab137116ee14585bb12f520565118293102920fe2e185c1044e035a1f5c3eb186e0d3c1a88c1314d230e23fcca1d14460f8c46647898d721e220dfc1bf10e11fde3fb8a208fa7190465a40bf802202fa3dfc1bf17351e164278c1081e32c6407847138e26287a36fc85b0dbd188642686208e9723dc3df45c7854a171a37bca8b143918663fc8a1c86b70d6c51043ab875628822bcca250f5e2b542e9445b88b6288224cc6750931159e0408c7a8a6f085c41f453390ca1bda298c22f0c3114ae153891489972aac51042a985522a421d7c3af1b3110b651183d312190f465e38a248793008400e8b348787149c1c743bd91c6262400440ef81de10fa1c6c9db05110b1601e87c683d722ec45f868683bf149c2ca41d18a4a144c5f8401589be1eea006c3cd002a003415682ab140e07443ce820f14390746006814b002905de21682c502ed063e3438cc8816b303451040159442003414d8a2308f611c44c98a25184202d4307860d115e0d3400a800d0536288c510867b054a264c1e48a25016a183c306834d12b625a4605860b012a22b445783c30af22da4298887112521f4c2658537143e170c41580d7045e1dbc3b987071991005650f86e9002a0bac2198b69185609e4284852b13dd00561e48a250dd2025445783c3002a25c43d24015801a234450e860b115a0a941e1881d0b86159c2f98b4b002a2c8a05aca210cf60b8450f40778a16164426b40158b5a074427e826d023a1242006c00d144224ec33d8a25121e24443c98a2116d21bcc22b400d944a287403b82270d3a0f0c04a8b9112fe00345118015120a23ec5238993079a261c56089550b5a127c05a8793001a288c52383cd044e267a05ac0b50326063c27e40b59326170c2d680950a4e1af43288b2b03be09b424880b50a0501de0068a23002a24444878a4705220f0c1e683c9152601dc1178799133d01de50e8d2704f223842e08527012a0e3444180eb0f0a287403b8a1d03d62a2a03bc20f0f39005652383cd0e96261c50e400d879a00541de83cd002a28845128077001a243c4888a9305ca264c4708b9d143a2fac34089550fda1fcc45d886515490ef64c989510d022fac50e42e585420a9c50382a114122e3c45042cb92da19a44aa409391f633aa03bc015079a01dc3408beb143901de1e6801514420f0c04a897f00ee009c113869d0792264c4aa859717c6127c076859b09be319a03bc02701de2f8a00aca250cf600341e183bd07921d4c293807705422e4c13b8a0901260bac091899b05a20b9450d895512a2127c4b6890f16d2043c1e88799002a1e645b4867b10b60b2c46e8a1d117628a417687fb006a2a8455285310bda26a450f4015998200543748a1e87a30ecc117822708b6287a049ca09054a19ec3a9843280ef19ec5c1893b1326243c488895516d201dc42d88d9117614cc2e185c10b7e32a42988a5107a101de24f8b691326149c33d8bff04f2349c03b822f044e2e042d185bf0fe6208203bc5270d3a29ca00ac77108ae08645c78154801b0f2416b800d0cf628942938015001a0f2451283c3012601dc3748a1e81270f2451283c30cf61d4c13b85271726024c26f8c66802b24ec4c9890f12220d345548b690b4616fc3f98821123609e45ff400d879a00540068be280ef024c33d8d1d101201dc50e4d1d872e287234ec0950d39345647d8bee8fcb1f945114c1d983a28922c4c2fb0b112b5e56b8a2499e3264c5a74bb5869a0afc5da4c739c1a39046394a61889229842224b89808626d245bca210aaa22da3c4c7890d6e34521dac25b1a310ebe6cd83af0769297637489d10f5d0b160aa8a5c85830b041624419810602042d6897c822b044c64740598836044420c8b6100b204520b5cb8919e203cc2d6416982d605a43e34ca78282123c281813508a2329a68dc0e310852b362aa82a515991c464c987109a2f1ebc2ff85090849211e12a84288597211c1654cf9920a33e2561c60b11c207d222dc45b1586115a1b5c3a106d52dce01d8a228c3b01f45b940eb81d61872687c49319c10dbe02c8b8706dd273e4e78c588c43020c3104cf993162aea67bc40507f222d2675c9650b9d2b8662086d1025902be057843e846b08d419446f78dee2b82674c6670a8e0a2a66fc2790fbe0e4266dca250dc227dc26843e187c2141c12e836e81b703a41f880da8df326344828a7488bf117c15744998df2126266cc2af04b213ba662ca1d006e03943e240f181e2331266bc34d12da2242666c40511b20e4a65fc0830e192d3615785ad16992d563748b54997310145744cb791ae28c2659c84f04b63042658c28900920cb2655ca1d165a32aa657c5c3103932b652c86830d0a13da655c491113d203e267828b09ee203a653ca1d032e23e42488c9b81022c2a203c903080d2f9627b8be48daf123c4f745f381c61b5a261c07d16150ede1db84c30be5325e48b8d0f051128164708b131409147628e81e303ce28ba64aca210ee61e1c3b64c938f2e136a502ca2112862022438c64b10e1210610c8606907f0f9c51e46dd891e28121afc841107e0d7a07aca1d01020f7407a80b68137) (ReplayFast.packedGroup 6 0x124444f832d005e170c02b864681db0094247859d143a2894077860f0c1a083c31f87630ebe1d843b2814b090e0d344cd862b04c629f412d825d041212444738a2305de0c6444f83e5077210c427b84cd022a1b1202bc6510ab10106017889e804b138c23880ef0c16193450e820f0c1e183431f87630ebe120429b802501da0c7c3154025944a167450e820f004a167450e820f06460d240208323064a287420c82b707ba0d0468c8a0b056100963158a7d04b6015c10488e7004a07c404589c48c57289450e84190c0e287c511862b109e2cc446088b90a521014539462b943a10643038a23143e28942ce84df16c20db4284836514e62a743ee840507720abc18084f705de159c266873f0c5617721b2c59d09be28745b08509144a0d3461d4025943a1244157889f063200941dc828905d613da1a4c25b067e239a15bca1d157a2c2c0718c788563167426f820906ca0ee459c404180820d2401289ef0511015e2ce8a1d14fa096c12e82090922022c44f832d1496009459082b100ae0ada271ca1d041e183c30687650296289435e84e314451b0e50f86a48d7b2874303803b0e920a7c24186210512043c5ab44e39326138a352c60f0c1a233c3e0886317dd19361fc831d0536288c51282ad055618fc2478c210632167463c84df137d18fe50e820f169630fa31bc8cf0b8b27442bc44e38b8a317211ec3d711cd08262ce83b4832f14245e140ef943a065c2578a410ec603bc104860b0c1a183c11483b712ee0d345124209803e005c3058c430772239a077ca1f032e03bc2718325144a08f410784af1482123c0a587630ec21d941048a251686065c294859509c628944d98ad5134e12bc52087630ebe18dc19287630ebe0bbc51483a107c6288c30588a9045212442b38b6316de0cb439f85c30bba193441146378da61b9431786a48413183c4518b43069a082420586c302be30045b08cb3084a098c12e849105de288c44f87af086218dc31f84cc8bc7178c2fb8730876f12bc52083b689c7138c4278a2489c7289450f860f0c1a0d345e043b78b2a2d34248824780860cb2077c0ef11b6155450e860b03ee07b40cb84af1482091c07788db032e16542948bbf143d091e248832d00860abc59c84051852288c01d87c5118a22e2077c0ef143a182c307860d144a07ec0fb81ed032e123c25787630ebe1d8450f840b0b3a138c5a1832510b60bac30e8247003e32cc228825b0b2a29bc284850312fa14a44ca8c3d076d138e0cb80ef091e16740f6860b0816183c3068a2503ee1d8c1a68a1d183a248c29483b50b2a2ce465c88e6848f12441578cb10ace1af4271873f0a5214245fd82470bb91d46495826d134903be307860d144a233c50f80ef17dd1d0615689168e3f0a6c5e246c3944a218c3e08a1e8d7b038c1d08c87196103be11e81970ec61d940f681f703f62894305860f10b62d0c19288cf143a18740778bb3187503be1758a1d095e2a7435e82eb01de194405d8a1e8d7b325c1398c87015e057a077c4af01de0a24658804901c626d2358c4030efd1a9638f85dc8cc312942598a2e896b0a8c25a464d8c561332323c7cb051115f63268c050e061cc20cbca1f091e1d8c3068a250c1e133c2be8a1d04121d843b28bcd0a5e28741078a2502960c9427b89f70f5e3004659864b0c6d05ee0cb811102f5138e18f82550b5e138c5b045af84aa16ba31bc62909d6044c38189130b1a28b43988a070ace095404c457d891e1d8c306860f0c1607ec0fb81ed0eca287451284cf0a5e236c2058a1f144a13dc0a58637032e192c2be463789be289427b82eb064a1874512863719662d842488255196118de2848cda8afb18a427587508ab3264c35e4535905e27fa180c279191109ee1138c9c847328845c782008143216c46c80a111762414050827b144619fc160880307ca1f7c46c898b12b6127c2df8238858324144c589508473288c40e88270c7a0c0416040a184f607e411c80a087a327d41e88ac50f4914c64cd881c8143287451187df11b224144c580a112a2256c41382930602127c12e86ae84f7262c42d88d90afa2c645548a910fbe27d459183ad117207e41f288c7117e209c40e882f105209ec028864f0a6a136c4648559080214c22acc72d136e287a29ac64f0c8e236442d86b1105a28743ef89f50d4a1e345188535099a1d0449f8661126a044c47a8ca70c6e287a13dc8d90fbe209c416885b1172231c5108a1d13ea251c2ac864f045e1e343618535099a0bec13d8935041e2bcc20589a911ea1b8c00f892b0769191e414882f0c8e287a29ac5e90a6a2212591c85b11b215f411c88b096332414458898b16312aa62be88d910b6262c5918a91143a2aa4510822715e52c8e48288b1163308e44a84aab964609ba554c6e30b9915f6548885b11b215f455488bb03f2262c46c87df103a2b345104aa9920a262c45d823912a115f63ef88d9155623642be82a5155115f65488a210aaa287446c85bf166e15f2555cc51120a262c3f689510442209a554c5bf0af92a46482885b13ea287c37487a4951708bc114845a94d3163c2674a51944a23ec2ff49a991720f94473499f84ee10041cc43b5855e16b41da49958ca20494394497f880a32f2272c5c1132e1392004c995001125ee4708b1492e3123c2ce48e7943a124464d82ae8013)) (q (ReplayFast.packedGroup 6 0x1ba451486f3083a2aa4431812716d20c3a20ecc6110ce2e9c1978849069e31bc43483b71596321421b841d066e21ba2afc66503fa2f341f181ed0eea1ba419285d30d860d7612e83e3091a1ba4662841883fb25b44a940d381a61a8409640d381a6328c6098351069e2fec638837319da318464240d381a6304c1a8834f173631dc350812d142a10dc1ae841c81a72ffc69780d3174e2a6c0fe42c789d2243c5b441fd98260d441a7832f025a2fec5cb89c110de242c49840d38dd21ff410786f701a6186404183d90abe1704107803b063a1dec0fe8555132619ec24e8951058e2cb444789750bda149c43c47fd841e00ec5bf860b012a30141f287ff0ffa1f1c3e280d3181a052c2498b2d11c2057c5ec86e6981b182c2e7867b15de24441a6842b09ee186c2b94c058c1614525ffcc050d8e2ffc6098351069e31846378c850d4204b2462c67b118930165ff8c1306a20d3c005886918c231ba5ffcbff069e1a844244bff80163184637886908461b1c6428a251946287c5ff8ca3143e15845d34bff865e21245708561172e2f425fec32f1091242e6388c6d0dfd1aae47d86aa8f7f04942e547a998ee1c743d4466b81c60204061462f8db6070c335862f0f7d1bce3ba86db0b5e151c5a186f313ee2da448587a497f7002c638886897f312740bd4b3b920a2cea50acc71190628525e8cba7153605325e3c00b176621a25e2c34d0c912ece6308c6e973731dc005886b10d21c746318c6e972324145e84b818432083c265467582fa13f2272c6750f321392084c1210211206640c8a229393266c23d895487d31dd44e440bd943a0fa405e42b381060aca5b3c6510f95270e4688490928f17a443f89c28ad30e745b3446188c215a23bdc3d7128d001e3bd800696ab089c5924b4b918e22d259fc60b12f510f650e801f003a124444f425784ae124c21e4031943a124404080308987130c50e47878db61dcc3c34b27944a0d342734813967e338a3a5c8630e951b1624885748caf243c4a94649851618bc362412999c604a458e88128ab31e843248656838b07140de81c3144219ec5b48558964724b449788249643021c1c84add869e1a844244453944a2f3456e8b3088870aac1ef411d823a114c2214ab3940e22841444a138aaa2cda366c6cd1566284a277c25d091a031c2778479029d26064c0895f12b513ae488890f193d0d9e1fc8c42824f1924275406586ce0db40938064881b28944258bbe846708cc20640bf85120a8c01780be963f13dc2974b19991e0a2a538c9f914e129de0a0848f14ed081e09e82068f9b27a43e64aef8cfe2a82571c325073a1eea56ac32507420e52569c14b0aed1ca61ca87dd012e14a4394480990122882565cc250da22572563cc8519d92b166308c84955314a43d24339846208a419c473d88a2114c24883f9065a2ce439e44a3894612ac517461f91c22c4a270c9f70dc22414270861e9523101447080d694972ff438b49ff8cf626344ad49f58cee256a2c4c67b17e50ebe2c483ae866f2e9c50e8a9b066d279e47a8b5484d709ac2288a6090eb0ee4585487390e621d458e8d4e938b23843ec881c8c031a8430049b583a610fa4d3c49107fa09b42c940e181c6022c07048098cf620224bec02100362fe2140cd2713260a045ce495d985a310219ccae30671251e00689408b5f1e4c4ae458394460a7c2c1436585d602ec3148289022616ba17cc02100360be2080c7c502020d92075ca1d01d602f249fc2a5126b24143de491387f2311244dc7c5010a226a46dc779197e2c2a467cb69075923264c98954832b2fc40ca48c59326165a451c7a10be21caa3d4cc8319311e463c887a9146120a66a186fb19fd068e1ce81ad03450fbe1f7839b0f751e1e3c38770802b0c7400a436989be0abc038836885f3137c12b82f8904725944ad4803963e30ea1c4c7730711076e294865103b62bba1e8c3d114491f5645a8ad311650ac61588a248f1714a45fd4039893a00e23b2c9cb13ce1daa3b1c67b131a254201cc9131206137c01c81788ebf043459345ed90c217b23abc911069a14642f645798a1215e23aaca2307c600ec477445d863a255a127c4cf07a1092e127824a88b3142450b402b805611221c4c78b0711045e086811687fb0ff422c845d16511bbe46c881c86d702041b546c9855e23e401a8b74880f101c0b946c59362323a361c50904ba2b9235ec3bf07ca1c52326c29b14b1191e54988b48c7f287400b801b006a226c61f46378b3a0824315c01f11cd17162ca82ae8ad310c43ea849f02dd15663c986ee89c7048427e4471944a23d45f7442b92a62c4c1a64365810a1d5c492435d943e31843644349842615a215bc10f08550ac647d85c482c328740718754826f04f467040d181a204dc0b08a2e822b0f5c58340ed845e1e4c10140258c1e2894012863f0ec6183442d88d9143a2ba408a80ed143d0456247859d11ce007c104834d124503b631b8a2480af233c5f7404189260a4c5654025804a28943614025804a2874107863f0ec61d7c24783df0b3a015c191834908320adc1a0820913de038c020828880af009450e80570aaa2b1a02bc02507be123c50e860b01de183c306820f0c7e1d8c3af87610eca052c07681f703f6187402b801f04b62a7463c820908320d941ae8abc80af2874247859d07be) (ReplayFast.packedGroup 6 0x24341ae40df944a23d437b40898112038c06f48b987ca0f5c45c4a6b893e2552461c49f091e173a3ccc7991186304c31349c7909e271a533cba90659267e12e82cc931336246c645e19442182c2f0439989be0c741cc494d891e234202bc057144925162578a6e92631dac56b8529076d03f620288d9012a03f2493c60b07ae0f9461a48a18f52318c64248839a6e21ba3e4c22918611c2e4e88a248d7b0fe402a4665945219ec5c08a26874f19941d346359a7218d2349c3e30d8506ce19181b28cf326245f344f1924e2892184c1a50611126629286b0889712bc2254267851212141334465891e05520dac1b517410f0e506826b0d690ece3138acb182500de1ec8036818309dc293840101810d0e612893084f72004349826b963a352a025c34303f607dc135804b04f62aac50e427b8686299c0fd826b080202541d98117144a00c450e827b04d20f0c3af8a0287870d0c53381fb022e09ac04a8a25143e287413d825b006232cc23886d6876728943748a1e84d709ac1a181fb14ce22845558a1c86bb1b5c144426b943e0d74135860b11c222c21aec031144a287415f84f70ac212646808113091e2c3a1a1c26b0062287c1e181b714da06e41518a2504de012c305890506ba0d0a025c04b07650f0e0a5879d041e28721cbc1130b190d761de86e90cf62c344c087730eee0d721a1c755143909ae1528a1c83cb079423284f0806328741a1826b04ee19e401885ad095a220c2f287db0eb200b41374343895a220c13582a30fb62872135c2770cf200c42d6826b08020e5c50e426b9442182c33d85e1143d01ee59c8a1c8063023400b852704ee047426f83c30aba149c13b811d0bca01ec04684ad110609ac00b84df133e0c8c1a188d9144a0a244ba803114450f0e20083c280f7023400b84ad1106149c13b811d0bca137c385855d0a4e09dc08e801709be179404684ad11062eac03d828905462894352848f1162182c5108759090e1af450e808115791c2e200899f06460a2402585f3143901ee046807b06462c8429e83e5128a1c2c51081b90f91251642d8a248aa725344a589450aa5196e1a6893a848f039412346278c4e310432d8a6b0c0116662cc8cd892b3287c38e8022924b12744ac4037806e249252ec19f188122ee46b88bf11752856343827f0f5d284e0cf8cce910b0c745564679895a2982058cd0f01622d5a029c67900a508ce2018232876301441d8485d91b2217444249f591b2217445849cf91b221ea4e0c40507f222c22c5ca210c16162a4bac84f02e90cbe1978c410cb629ac428493197fa30b432d8acb18262142433c6a119a21b44609431f90ce0c7a128c7bb0ffe21a43d4825086cb1bac1b248db91b6287a485cca7143905365fe814c8d27359434946a39aca1a8a35acd650d6924266b186a290e72f5c43948d397ae3542438cbd510e521be5ea8d5087d70fac637484987d631c2005c3eb00150d3e1a78c6e8fff0d3c63847bb869e002a31cc9c10c711c5e4e087168d43270463646278d42189a3cdc6a110910cbe19786268f131e6c3c4472998122f12364c7bb0e5113be14984ee8cc704f436445bb971e2aca127c24f1449068e48889f4834306840d141cb8c0616ea0dfc1cb037d049e33181268ffb216c56a42a5854a284a3e6c84f154d1e7e3e68a248ebf216c571415b82b61d7a3bdc31d0ef51c8e4e78a248def297451246c393a61b0a378cd1b14391ac611686b08c3b0c8c30e46a590b621c2324cd151449188659d8a24821304ec08443e987d2288230cc79f14490be613482f88bdb17ac37888d28bbf034c512437399421a84424834f174e2f4454d8ae117f60dcc36d8ced121627045a48c1286bb182c37484d906ba0ef465b435d946204b645f88b481a7034c51086e91692034c6508c1306a20d3c0058c6118de21a41b98ced190a1a84096433793262e7218fc8690bd9095e042806304ae34a2103c20f15a5034e1038bff1a5e158c0694207863e0cdc0f6820701a600ec3ba88fb07c60d743e3433797fe34bc0698207063e15543508849069e328c5e3837319da21241a786d118c231bc6428c41066e199c1a688650c0a23844584337972e2f4218fc20701a60c7c56f86e10eea04f41078911121e2f4c2d7431f984a0fac069831f0ac22e9c197884915962fec6388ac5086e0cdc623431f81a6107456586a11091081e069831f040e2b746518bff1a5e157c107814b178e15dc1b98ced17661ea220ecadd19462fec638837319da3184642420781a6081c3328775061e1a9218fc0d3040e0f8c18f81ed0c4200ec3e3431f97fe34bc069820713a2224c43188650dc2328c18f8bff1a5e034c2af820713a2299c37087af044e318430c87230bbe1d245038294863f19243338ba7065e21241a78bc706e633b43d48c6118dd09466768372840f034c630820717fe34bc2af82510cca264c5a7425190ce328c56e8c6f10d20dcc67687a9044e297a103c6e117fe34bc069855f09ce0f8c630841d14ce18642468ca30d4221241a78bc718de0dcc67687a9190a089c565803b041e081c0bd81b70372281c2508251106209bc04a831f049a317c5148909055e265c13c8b79104918666518159184a1a841f58849178e31bc56585ed958e0dca2afc66903f910765ff8d2f01a6157c33281fd179a0f8c2b081f70eea))))) (q (q (q (ReplayFast.packedGroup 6 0x864117876d0c1e1a7a355c38914462bc4307860d0cb519d669c8d4b1025196647d893a8a2f062c28b45f987d219c44e986e9109e19bc3068a17069a1654626851794820aba258c81704da11442c94389871204f450e83890452091c3748ce709621dd412e8a1d041e127420c8606896328741f18229048e083c01d8161093a226c0bc85ad04da06140c0844488b7083c01d8bf888832874681820f00761274088889b077233721c4c3890001101e3b98b58871324444878b6907550dce18e83f910f10da601d8406867324840bc406d8b8201b2198ca1d066200ec2418356850709b422884408447050c37489d3109e285c2ca860b143a1e5447e821712f6288a10bca1d07b200ec24e889a83f31ba41c4412d91ae04b20bac671058104364fb886310ca190448286e9045e2a2c5a1857d159d00ce1988033093a0d5c1448817021e196207bc07d022901b6036886310ca190435d89510b7e0d32036c06d0cf60b02036c06d0eea1ba450e810d01ee08d435581f90eea170c50e82350dd20cb44e98a170b2a124452084e917821e7c2fc890f02e907e618e83d7030619c42e181f904ba288c4b684bd163907e62e18671065a124407382470d762554520849f095212e420c806482eb19c45b484bd0dee1e1c4b584b081ef01b450e85c3050603dc20288b10b1e183c32d40f780da1ba43388775143a170c50c89d9012e088c0c183810b2901b650e86e900da03dc1fc831d0632060c0fc83f90dd205d4307860d0cb507e63748a1d00da03dc18e81830cf61d120c4c8d1093e12f452040f781ee1014458858f0c1e196a07bc6e9143a01b407b813f027606cc0c1806d0ae236246bc8ba717fa304c19787ff143a2a6c5cb86a10dfe03dc09e8ca119da0dcc2e18d0d10a621cc2b2887d1b5231dc0cf8a430e3a2cec13d8d911b422ef4446813f027606cc18c814308aa1ba470b81750c1e18341a68c4d12a60624374892312ee28744e88965123a288c52083e311b60da20c4cde716e22a34720418384b62a7422c897c82eb050c50e85c312020dec117840b01ae0abc04883570d7609542cb84730b3503de07b84051162163c307865a81ef2e9c5fe8c13065e1ffc50e8a9b172e1a8437f87bb10d2170c6868c7718fe1c7455a84371b5201b42b88d7908aa1ba470b8d890be619ec3a2801b0042062413682ed1c8219246f380f708a212742ca8807142d03de69688710aca21f45d78a8d16e22ef46d08d91100229b42fa83390046350c06b8ca110360b540488a6b15a20f7c63c406d943a01b42e181870dd2274c50b85950d5a1d12036c6e913a6285c2ca8a1d0b8601b420283b914a605d4458858f1446183c1a681830286313452084910b6a03da036c5c300da287437489d3142e165433d87448307287401d849d07e2100c1dc89e31386085410b832d10ea26e40418925030619d2036ca1d0dd2274c50b85f300da08bc12380d70b5a02444b0406d94c6050c09e86e913a6285c2ca8a1d08b61dbc307860d04320d346268a4109220abc01a831b00d90626010801f0369043628b8a1d03f202ec0c485c30eea08d4123873d0ce20fe437489d9012217cc0868775046a091c33885c30dd217cc4e98a170b2a0abc52086bb0dee12f455d896b1222243c5b4879f0bf21e1c258410d863a0f5c54b84ff055e1aec55989551446127c08685028313170c50e81f907f21ba405d86b3027e04ec1c381870a6e0f5c3a885c3143a1ba40c4852915f624ac488890f16fe2da41ab845b04aa08bc39e8d188313170c0c48a1c8d6728740fc83f90dd21acc50e81f90b860fe42f986e913a6285c2ca86ad161a1b4c513849114cd1ace18e83d70d5a1d443a24517920a1d8a086c10d15fd13fe18e8750846b08bc27f42238dd2170c5a48ae3092204e435b86b30e7e145a0c4cb7f06ae276c643873d089a088c11a41878dd2274c50b859516fe0d5c4ed873d0312061c5074b7f87f202444fd86bd031229023a8c39d0ea21172586c8d11482266c535481791f228741ec803b093a2d1c46889c316191d163748b7e8d3f1ba43068b2683f31a7c3a281f90c1a196a3a2c6b708b51a7e52c8b9b0d3e07e4306865a8d3f19c437b86e911621a7c40b88df12aa25ac3c3865c85071ba43ba867113a6316459884e9142e243c2ca8b69163a22c445984bd05061e1c3a24b9b8d5a0b043568a1d0dd202ec5bf801b0042007c2ca845907692dfe2e186b70d7625544a8849f1222243c4e18b6915c6115a5bcc80113fa29b205dca250d661ab42df80bb09ee19225abc07d1731107e514841e8af7289437482b081ef15ec07b832c89ff08a427f4b3b921a34e2391ca250dd223ec3914b1d8ce229042488ae3065a08bc3b74a858a52164a210c42117452566511803b07c609743aa8a851665236e24888da90b321644ac49f58c1a27d2586c8db055d2c1627b88b295c708a41964ae18d06233256ec1e3048125662ea828a835f06bc4ac4ad584c605e463287b2825304a46be4ad3985a297222dc13d0286116a50cc231143100de511829105fe00da486c90d0fd52b2e20288e114312b1e67186a2956719c44b68954813f027c29e4aab8a0a10ba553cb0508bd1b7e4e886de94db34dc13d47bf8a4e1efa4c1c84f154d25864ed835684f7234c13d490d98c2333a37bc98312c225521aeca2304ba) (q (ReplayFast.packedGroup 6 0x27dc374875d0eb61834307852f099e13dc2be8cda8963288c46085aa88e71ffc3d4446d9a6e20a2230c82f08c110ce2ab859e882f12843aa4403972e27aa1f9c76916061a1457043d3864a06cc50186d6879f289426c8cdb139a01da1ddc7190f590e261f28cf68703243440c4033806628921b8c67b0bc10cc646b88bf11690a0e6c48282852f10141fa81f485230fd414883ce8507232c0f38d9084d736242b8887c847b105c50941e7921209ac35141e3803e007400b823d1439064e24a8b28831719ec29d406d852e01b20c4c49d02c208220b7cd4311162de209fc693028504ee04b8aec80db00ec24e8253192100ce019867b058100ce0368783006501b603689050ec5035e66f8bf681a3135c41084051a0901b60368a2309e601b451180d1143a035c18e83d702762cfc514413b806601b4511867b1706077c37480d1143a2e0406b83d7017204fc09d816f133611cc2ce82af006a11fc00683de82df287433d86e901a22e0401981df017204ec09f80d707ae149c0928a0f088e246423f40d7943a034401986e9158632b452c892717020c9451481df017204f440440b98312289a036c0d10ac20344374806d0cf6035c37480b90065035e1e98a1d00762e0404240b9817228745c08a1d00760cc40bc40b983be23e2036c0d1006601b424e825d11c2314c5758cad0dd2287401d8b8102de044449c87f1017103460c586710066149c092806d03c600cc0368a1d01a2064c06b41e3944625b44768657097a24445b48283148224f427b89c1143a124439340d1943a0f8c118809501b6091c29381251346111c52080d70b5a137c02486f11582159c040840303c603441b841e383660df4219418b8702218c432864100660c940368527153a287409289a301ae062c1188a1d048e02541578b4102ea159c0f181e708062ac21c0c67b006601b450e80950462077c06b8235031706240c58a4083c3126c25c81e0846b287424881751492293c43a4175943a091c47340e193360a0a06bc231048e077c04a852701122a44157811d148209e4298403381c205d40708b5f006601440708775046a100450e80d701160e2425d867100da1ba412385ad077609dc1c0859287770eec02884bb05f22c721ddca2312da07f42c38911163a060c5b4893d09ed0e263ba8235143a100402882770dd2035c04582470b5a2a14598430f8cf60c3a070c0e1120a1ef20c7c9050dd20ef430586130b16325409686830d0a1ddc27b818e81d72904107813d14721e542d686d309fa14a40ed80eb0b4e0a2a081c6d30a5203aa07bcc01041e04f451c83b481d72904107813d147216b451684fd000a194468840e1943a03ac107813d006601442008229071214ac07083bb081619ec49d8993122223ec4478955066a127c51182710312040c07b8c788777287401980eb00a2100411480e107120c744fd852b041e12ec39e84fd148204845168a0904960a221c4c033143a0e246568aeb0c3e232432d8aa10ff625621c4ca1d01d6083c019840b045210040288277097617cc00088fb1482137422f8a2d076a0bb42908507060a3202124c6510d91050e19285d281d70004488890f16d20eaa02fc3df051100ce0198905000100ce0a18b5f0066050c3ca8a1d00da1ba402f813d041e24ec48888fb121e223c51c833514460e2418e83d71452092450e83d7111e243c48887950d0a19042f588e109ee15cc0754249831228b408a8aad0da6001404185090a52092450b85e7057a169c27b4389943a04f41078a39195a296430f892703120c943e98a29155a1b4c01e85050a0e14843e28179033a2ca219aca1d027a083c51c83e30076026c24e8bf902f2226c21286d304da1414283852105da0c2c5f8405f82861ba449d8911121e1312019c14316be050c561805f0cb22cfc019410395860fe409e820f1472274c3ca86e90b5a19ec0c48a2d0da600141368529142e0c9458485a7136e1cc43978651012e13f41ca8103009900ce09e87950065041601d820f027a2fe4369405f8286088c5614033943a274c3748a2307b200ec01980e3010a017c47e86830d0a223c46640339446127450e803b07b20fe440b803304b20cd404887b7020a1b9a111c6e90446184a038ca1d07f20f6425880e300e22c2a0a1c143071213cc5114143828615c46c48d430e3a31dc5cb879b0f7621ac50e8bd1174e29743ff87a9071234b43638a230df621dc6bc856510fa2a6c60986a118fe2ad42fa88011b2236840498de7107228745d38a9b172e1e6c5e88a5d18261a8463f8e171b1211547208a8d16e211b451d8ce31a9634dc16e8c610e2d061e0e2865a82870e245118a1d0776050c42783f91886274c3748a17030e165402185168287274c3748af112ea183c30688d511be0d344e3896f027a050c4f484071376254a1ddc9d30712288c50e806d0dd21aac1fc8c43077608a4123873d07e619c44b688ed097a244452084fd0b8a19442948a17161224f42d487610bc50fce50e86ab07760fe462183891446083c4e986e91182213c50b85950da623e44688a4102f2127c02682630f650eee50e86ab07f2310c1dd8775046a091c2fc43bb8712288c50e86ab07f2310c4e9806d0dd2213c50b85950d3e16b4157859305f623445208279093e266c40e83f30776208445685d509991a7e3748a39048e) (ReplayFast.packedGroup 6 0x1ee51286e9000600cc4278453166214a403d8a1d14b208a41db8c43080a163c0fa860f164d02de0198003144a1ba42298b310a5201ec50e8595109e055c107848f01de22cc1f288c116e6226a03dc033095e29042ca8a25109e000c03d8a23118228742c086bd0452022c1db407b891a1c7a03bcc4319620fc44dc84e28083288c4b684b0800700cc25780b70006149c0ac823300ee049407f8b6d0462287452089a3092202ec03d8a25109e010205dc095076e036c39383a101020df405d853c816f05640018527024a01dc4d18033095e290407f8a1d092202dc50e8033095e01dc5208003024a149c07f849116da0df439340b7816e000c11880770a4e00cc06f8a1c82b328942b0807a81bf02541db80db031a28a41d0808101770f9c28e40b7944a213c020807a816b0c740068a9680f7289403d89d111f6224c43288631286215203dc077000600cc51286e9143a01ec05b8033144a2874511803b0dd224a43aa864d10c6281203dca1d006602d4511803b144a01dc00185270b2a12bc52080950d7a08c40a0825d07c62ccc2808b4d09be02045cc89a9080a01ea05bc8e10c16149c2ca8b3f04d622c44318a04816b00cc0a08ca118260d445d3832f0ffe067c51286e91486334437f8ced0f7621a421b807700061efc6a186fb10ee149c2ca8a1d095e290404a86bd1b5208c422a8de71bee36242b88c61035e222c506887d175e02d46bc867b02de39046c88da1177a167c2ab8a3b105234dc696803b0fee10f405c40b5909e08d203bc371016a288c50e803b0066124c0018af9012a28940a0807711ea274429386e9028611c406f80bb125e24b406b881d120622a45a282b4816b162403bc0770066289450e80b5091a0eea05aca2500ee161451140778066000c11e8125095e28943748a1d016e056405b8033000608f451286e9143a288c03b826b031d01de5118033143a0504001823d091e28943748af90462270c4c589050cf613644c0895b12d202d42c8878909b6329403b415984ba0f8c0a0894d046205641e98a2917120aba135c141129a0f5c18e8664847b149c1368451089504b63748641025a260450a418f8dd2182c48383bd0cf604b448284cb09b226043bb8a30821b0f941eb8514816f289437484528007102400140799a5a288c6a186fb102101c618182ae80832f0416383e88007289403c8a25000623ec5f7886310ca190442a40039942304c1a88ba7065e1ffc3d48ced143a000c2ef819f006601c45218cd110a621cc08680b71af215946c4857110fa39046fb81410e3a31dc6f3818f08aa36a40208c61175e350c0b78ccf1b221fac6d0867504472ef451d8432816f00cc50e849302822894374884f1662139c2948a77053613a448784eb0b2a270c5b483e50b6a0fca001ca2500f228940018c211445000e6968ca1033e304c5d3832f016e290c668885306a21ffc37f8ced0e3a31dc3dd886b084621cc69b886f078609ac50e8a9b1b52288c0868df71b12379c22a8baf000635e42b88a6d1b222e5c6d08bbd1c82167c2ab8a3b0e4a1fac630823c800700cc05b8141091e28744a68a23021a289437489d3109e23044ba8a1709d610146218595138e0abc47c8a2713e6000c01a8b47043222f440687130bba1f0c4f040b7816e288c038818f184228920c7c033143a0c741eb894105561d040a0894d1216043c1e740b7944a02dc0868222816f00cc50e8a250dd204344e983f91886213c22b4071944a01c403cc6e90f2a19ec402407188aa04346fb80710ae236246508c1306a22e9c19787ff0f5233b40cf8a25148633444298d790e3a31dc1b38a1d18c2333c3f58d3904f636446d0825110e6159443e83bf1b522ef430b825d006605044a683e30076124c72084810eaa0b346108d891bce167c2ab8a3b1052058423c4071944a04341b38071143a00cc0a084930dd22cc4294884f0b2a270c27389d3007612040c78a2b09d2243c2758b6907ca0dec54580b717ea2e943a38079196101c651286e900662cc429489d302820f2c03844578282253450b8a2b126217141178c0f14710d9e5128a2318420d9c22a85711b1232840cf8c13174e0cbc5218cd110a60d443ff87a919da34b46bc8a6d1b22368412888711a6e234c1e1826b021a288c1df8da9177a185c7208df70e3a31dc6f3859f0aae28ec39287eb18c2333a1dfc3cb078a0c641df8a1d0066120448b846f028212bc4a683df079e04840878c4b14dd0f3e144807d0986039408a43679446063e0198a250dd2213c59885291182139c0868141143a13ac1b3869f129a1712086c4c5031e0434310418f88ae288c51289f7006605043748a1d129a241433d8c0113020f3c5c0818f1472133a1e7ca250066050437489f708ae24146018a1d180215a44a68a2309720f3c31044cf87ae221225cc4f90d79115e4c18a2486bb0f8c01d86e913ce097449588ef15ca0a6403e835c821b289450e83e3006605044fb86e9120a04344a6825d18021e140ba43cf806628740a0894d091e28943748a55120a19ec4c0810d0a12101c2b489c308ae12e4618832d0ede170c3cb83ce88af1ba4203850908ae0dec3cb8a39144e1a1c26f88d514f113163ca8a250dd219ec40243bb8c5e1dd44fb86e9166219bc27b83e304ba2b5c495852f15ca197c30680830ae6044c1dd89488973))) (q (q (ReplayFast.packedGroup 6 0xb1e5b88896856b364c6d1429b9b22222213dc7bb10d5002e005886a84d7002c43442619c82211211ace410a7108ce72085488323064451b414d964a0532068ca0101a1035e53f80d68463138451240ff895603fa111c6db080d084e09e845a841b1e6451041fb8dc21b7a0e1c48f14d506ee3348cf0834306ec0d041bf838606fa0acc54102b107de1b88a2083db125418441e98c72074631386a0831f083c516418d862e09820abc71b0ac6304a0a6cac101121014657408f8656023a096c9ad075d03ce0798adc80870394021832c823f12ec5534117881618da086c14d1881042624e899e820b180c17340ef944634b423640eb91ca2072063c4d70d76209205dca2513f2103205bc8d90fae209a04cc0030af501de18986ae806706dc08f4009944609742c14003800600cc51280090e161b6c50e807714460f8c47d8c3b02861c8c514810512ce224203bca2518420022019c009144a274447a8cda8013002401980ef00050026001803300ee012c04c88e10012313c2e082790aa6207205ac8e1162a04345ec8a28801301dc50e80b70012000c01988eb037223ac0db807a801328942c28a1d144a000c01980770132238458a810d17b228a405b80090dd2055c4a6848f0cc6255c2828a0310ca218c05d88eb091e05640ab80b5001a0fdc1f6824b17e2266450340bb969602ea05bca1d0006026451281ed018e02dc0638033095e290403b8527000607b42aa8a1d013223845128157162a22c428a832507ca158420f40b794460f8c2b08a23006612bc52080770a4e000c0ab80b7083e04ac191807a818f28740018077006628943ed8099001215540fd88e1031a22c45a5861f10c602ee33d890503f204b204cc033000601dc0e88225012a287406d824701d602640198003143a03ac03b877b0fb608941238a250dd2114c05d810914460f8c12e80c7158202041d08405173222c2063c18f018e12cc08b40c7943a00cc0758a2500ee000c05d81590212288c1f1848d0dd2114c3ed8225012a036c1238157031e1e741068117094a1984194851303ca14141578cb3018d02660ac809883a312cc24c4117891a1f6c0ab8487120a128408b89f709be295c6018abe831f288c24681b70942241419e850919b50566245850707ce0d22084c585144902ee00180330dd2114c0ab87db044a025406d8247129a123c475820f0a6e137c0db8159145a02ec65983250a0a04240e8819917e21984358410996ea00bc14482650a4e0e42075ca2502120c9450e803300ee000c1128247012a036c2a5854101321ba4229818f144a03ac50e803300ee000c1128247012a036c2a585410b0a02620c7ca23091a0f8c12e81030a1227dc52b418d823e01ea084c077000600cc51286e9143a0894123809501b6152c2a0809903f61f6c0ab8a03018e11bc01940c7938232f439381090922031c08b89ec8213096c213842e81d72874019807700060894123809501b6152c2a08099144a1ba422981fb03da1f6c0ab894d091e047c0ac8a2d04b602ec19287850a0a2fc45ba802f0512120412540bb84b6280c4e08569197a0f4a04cc1df0a4e04945a689a301020e8428e407b882e288a03bc03301d602ec51286e900060424305860d0c1e01dc084860b143a289437480bb000600cc03d80eb0452091c307860d031a0c945a180990ca20d343724099895e13f44a28413082202642b3418d869a122c2578a410452091c26f892312ee1ac41db89a7188602040458bb1077214f457281b30826138a03bc07710c61ca203bc4af14822874114824709be0d340c6892312ee07a41068213084a1ac44d38c870c3a01da0c6ca1d069a248c2128c4307721bc2084c0bb0eea289437485ae8207031c55640ff8a421dfa075c0bb0de6289206fc263085102ee03d80330006055c50e894d041e28e426f8103097e04240198a1d00f6000c0ab80ff0cf612bc05d820f1472253451280ef0dd2037c08688e114b22f644318a29083e2ab407585291222300206fc1030066000c0ab80ff08aa12bc6fb80bb143a083c51c8da918ee1c7460983510f7621ac077848f033e01ec2b88d791bce36245d38a9b04520cbc5cb8335148605643ff8ac50d4234b453786c718fe39040908c61156a037c667807910e20b746c885651a6e22246d08829175e088a084ca230256063a07fc0330006055c50e894d00f6083c51c84df144a27dc08480330006289405d80ef01fd0426511875506ba04ac1f1825d16ae1282081c0330006055c50e894d00f6083c51c84df03f60424119818d006612bc512800303f6055c50e894d00f6083c51c80ef0dd207dc3ca823111c204345ec8a29083e2ab408185291802252c29a41f7831a000c0198157091e07ec0848a2503ee28741078a39129a03bc374861d02b2198c1db820904b609b4294892b064a120439b423394461d540c7c3e3053e12840d9818e8463042425785e5017e0c8c29f8a65012e117c537852913290636019800302ae28744a6807b041e28e426f8a2513ee0634511835d0eaa04ac1f183250942063e03e853c831b28940018033017603bc07f415998860e2437840ff99261ba433d890514aa1e1c4c084d9139a1a1c2c888bf1169037e25a8091076102ee019848f00f6000c0ab8555063a28744a683d7041e28a451c811500fa110c25f82ad18f1) (ReplayFast.packedGroup 6 0x21dc08681570ffe33443d4885319da222c01040659826189a02cc051144a274c37080031442083c01d821300b20f341d1405986d2213c50b82290b2a091c1578c4307720212028cd790746120470b8df71a861c7463b8a250006328c22a8059144634b437d806518260d4413d842310ee15940c28da900a2061402c806518260e8c512838310b60152028c0931bce014403c8ced0c4e11ca0c2c3cd074506066098626828728940018a2111f629444b28a9f0a520d9c52086d280cb016451183a30902158a028cd890ae20142030ca2513f2146430c405988aa35e41d184811c2e37dc51286e100062884107813d194600ec06983e3093a097402c825d093a000c510821307c600ec22a83a3090237dc51286e1041e01841e683a280c336a419a8065121e24441df8d8907862a4c30f806f0516027c3298325135616f43db863d0d361a5c11b870d01060182032ca25074612041c1800080b3304c51c8d03025605e410a835118c206741a787a919da0c5c2b2805907c615341e38aff00fa019406140599b52050c6f383cb121e24441df8d890ae221f45d7889504c20c54119862d1c1e20d45de89d502de214c635832f030a06045d384fd00de0c9402c43cb944a0e0c00043c38ae231846f38a2501a635e470b800319462e9c54d8bfd069e1ea467683170aca21f45d7889504c20c54119862d1c1e20d45de89d502de214c6358b9702190efe4fc885b010a1f1449589bc866b0cd4512423787c60db411b43a380062b7a1b4ca2509ce213c1d1409f921e244404f834c828712740018a21041e04f451289d111f610840a18368877b000c56f433591f60cd21b6c08107420db21abc9d30dc227dc4e3433598ae19cc51289d118ae19b461542ff8ca62d3a081c32507c6097419a8293091a040c0a7c2ff029d040e51289050dc227dc5288c0102050cf6250848106ad0aee24887c8827f385c01040a18dc204fa02aca2511f6379c488890f1af2350c1a88c770e3a09ec0018ca31a5a108c51186fb10ee15942b884551b5201bc5cb8ba70c4e2a6c0e887ff0dfe214c67680ef02de35f4443874f067a015202fc2bf07c628a44b680a1097a290411482470b5a137c1578c7d09c609b4146807d0576017a11bc41918f901560018a21045215c422a8df71b521d3c5de88351c1e08d418a82330c5a189470b8a4508ee37ac58b8d8d1b12015411b43bb9bd6383c52282350c4a08cc18a43b1866e091a1d1c90f122201ba189ce170625099e271825b00fa099a1c4ca250dc21c7463b8d2d18d6214c69b8a6d110e333c3f587e51afa1d3c5de8617112a098418a82330c5a383c41a88371bce2c5c1588988870b08c44c5867312b50e0e51289f906910dfe1fc8c4286fb09b4176437184ee12ec5208b6b08a20be21b3c31d14510d261a48a2486af28840db8c488693216c30c433599f22892184ca2510b624141e84283944a274c52083f918861b8450b85c4830701bc0c18c43077228a211bca250dc2216c46c89f903ee22e449583668307091c0c182ae83ef2a4c5ed405190fa01420f3cbb7144900866968d8901de34dc01083c305060a6c184419b84660c520c7c2130da50636169840e82cf1e9c471867882cb07a40114141846e1fe2099ce170c5904163c787a7146102ee30488b081431824573409f8ca616f4646409995261692020c5db0081008648481e70df62eb2001c021000602ea028cbaf0669010e24e8598804300840018a250dd21732010c0430f0600840018a2510b6182c04c40438086014400b80190036063c0fb802080a3000c010860b144a216c04c8a5911ba2ba404f803300a216b4293859304f204ca028c08100a22af4242409f83ee008204cc6e913f21e542f88afd17861cbc48789110e0a1c0408286850ead0146040809f161500860a0802107b6289418d82190802039433d855080432894001885b00422d6c307860d069a2bf2010c141144a1ba4001885b0132014408f8529125605940104051803a18aa010c05109761ba4001811f076a14a40108c33014219ec487891116d22a2a0b2c63714b605940b386f10d9e16b403e884706ad050651286e900060dc40a0848f069200d40cd8b4503190dc600188d9144a216c57486e906e203943bc818c86e30dc451243498006216c46c809915d2123c00181970c6d06361ed818d01ca236461f820f1326207c33d834886e3000c42d88d915d2026442d819706e10dee00e801f03c626a21b8c637093e19ec46440a191f22cf41574043944a15840508a23093a02640508a2304ba000c512885b032e10241f186e90eea010c20c8ae4808708a4021424f94822ab20fec48d100d028651280030dd227e461980a1063a306c4fa834c80ab0e141bf83830b2a290402a40a18006289437489f91866236442d81fd0fbe02841278a690c1a1d342f7885d01060e8c57a41fd86e208a40fe8a250006216c0cb88d915d212bc1b34371944a000c37489f906e230ca184c83906110dc6374866f07d218341a643679482091c55641fd944a1ba4338896d03fa25542c3891116d21ae449b435d833e25721a4c6b70edd0cf65d78bbd058d04360cf810c86272264189433593aa0c22195c347068a27ba18bcd4310ee27f44384309912a2ef41308835062a383c184431384c2383c20a83098c5a08ca173c4671c01)) (q (ReplayFast.packedGroup 6 0x289401089590072000c023832500aa28a402083df1442006400f82bb10c60f9c1ee88e107ca191c0dd82eb07420e0c13b86e1041e04f41a58289164214a4287852118761e2c5f889cb139a2d840bc82630f6610c44af882b0bee04144bc406580d60a5202aca25008e006401089590dc2000c510820f027a01540dd8a3880ab0c9413b84df05da0abc16c8cb3134a3002023c01900820f7c1c18039004209dc4ac8a250dc2000c510813d124625dc2e5812100ca000c510820f027a006c01a8047005a0aec5bd81b300a9019626f8065003e020415d8715155e017c5b2406584ee0bb415782df0ad22a0c0d9405f957a06ca02acaaf00fa1f8200cc38300322892020c383004209dc4ac8a250dc2000c510820f027a0b8c17482d50032010401081bb12b1010651c82ed003e0aec05a860900821ff427b808705d60a8c000404192ee00a42f98073155e210a00cc019003a046c4a28000807300844ac84bb144a1b840018a21041e04f41eb852b159a0fd41b380390082243c4888a4106e2015443288a5115e13dc02f896d0ca616a431e854512a9017e51c8a2d0b5a099c583405587ea09dc25d84ff030a29ec15740418042000c5108acd144a0e0c000403980060f3456f4021944a00e43e680210072010451186fb1a5a28944fb89051a861b8438e8c7700062884107813d033e328c6bc87af0bfe186460185091bce2fa41848cb31b1215c402a8c13147223441a882af155a137c13d82ef07ca0f5c5b084231b52189c43b87ff0aca1ea443e8ced175e01e44ea8bbd00be00e40108a2513160104511805500ca1b8447087a10b6d01966098a4280bf334442980ef1afa363458b8deb05ce293402f82631446381c2b7841b08c1017e02c883b08d20e044194059858e31ca02aca25120a25b41c24041944a1f3401d8a2513ee2414370800314420f8c3d78c030a122afc269835317d2084c084836f026e16841c240399a862894370871d18ee000c6518a211bee0104609835104f600e44e98bb900aa379c22a8059144634b437d842310ee139c42788c1121e24440328a1719ea1ffc5d387a9153608a467685f500be28944e986e1142e16540018a21027a083c51c837f05061b4c47c804d02222b5202fcda912ea10145cb8c4303a20edc429813e80b3000c510813d041e010401c8a2513a61b844278a170b2a085c1b4844080ab21b401ccd790e3a31dc0208c1306a209ec6fb80211a86000c65184550eaa1bec2b880391a5a108c43b856500b236a402a80210eaa289437088fb09e22594432886318a901566f3805f00b200e451280411826000c510820f027a0e0c42d83ad121e244402a8bd280bf362443e8baf112a189c3ff87a919da01e44ea8bbd106a383c11a8315046618945228deb162e36346be80ef10a631846354059808200843aa81431bce000c51080591c2e35e437d8d430e3a31dc609835104f6328c01c8d2d084621dc2b2857108aa37dc0ab8041144a00843aa81430006288409e820f14720f5c1b385ad00b2385c18e803908aa35e46098df70dc2328c4fc838310b62a241de892b121e24440c089cb139a150c2a683c508ba221412782091a320ce405c82fb0272266c254849f04c600f439f87b30f62229c45f882d105e13344a3885913422f7c3968221020a1bbc63082791266017c2c9833b0749055e6c4887d0c4e1ffc3d48ced00f2275441c889504c20c54119862d1c1e20d44748d8d1afa03bc4298c6118d5050e1eb8142807300840208003144200ec1f18109025600e448b81b28073083c09e803b02f200e41f1821314720ce45568a2907c20c2c2828c2f031d017e37d8d4306a2094443b85650ffe1ea467680790536289437082b11bce31ac42980ef1afa363415a8839112a098418a82330c5a383c41a88e9135a0eba020ca250dc2000c510820f042a017c4e98369109e2cc42948229048e04b42ca8a21055e0bec1098040825b310c071840507721f144ba8b7280bf085451280210eaa017c0dd8335174e2a6c5cb810c80bf37dc22a812d1b1235e401087550df6350c38e8c77042a1e6c13d80031946017c696842310ee15942b8887d1b52055c0108a250eaa25b447d889082af379c5d788950ffe1ea4676807913aa2ef441a8e0f046a0c541198625148a37ac58b8d8d1afa03bc4298c6118d504b66bc80210eaa1bec6a1871d18ee289410a879b04f6000c651805f1a5a108c43b856508aa36a46fb86e11442083c0cf82b109f627e41c1885b07ca2e5c4958335174e2a6c205810d025a18dc3ff848f0f52385c0ab8ced18c20e2202fc0210eaa115451282151b5237dc37080031442083c01d8213093a0f8c12e8109046e3624197834f12220cd41e18229122e253c0c1832500be13da0c1ca251222243c0018a21041e060c3e3832b03650d3e01081bb0ea90cd630f809e865f1d5451288fb037508de51286e1056227e442d8085063624ac02142158042000c5108059042a158c51142158006288401080590006288410783d90076127410985630201061627f831b055d01662aa84be804328940018021120a27dc30c886510c62e342408ade80a304ac57f402180a22ee41d184811c2e37dc6a18a250dc21c7463b819f0006328c22a8059144634b437d8021079a0e8a010cda906d21e6c62d8ba704f6379c54d8423172e) (ReplayFast.packedGroup 6 0x289443187e6802b28944fc802080230064512801d002224143df4011944a004437084e68023005400e89590006288400c8225041e04f4512801f120a262c57c861f0022023404083a1052a06dc00d832510c61a9451482ff0a4a144c0e383dd07ce2fc405680b302f100465128015003a256400c801f06122be430f8be9131624140018a21044a083c09e86e1052a0044192886305fe28e44688a2709be09a4659875f004e29fc1f785050a0e0ffc17882f3039e0652008c00314420064107813d044a0a540db8a250dc2007c18487db120a00745018039002202fc00040398006288400c81b7144a005400e8959003e2be430f8be913162414107813d036607042b482ff1339007e00e87bf00310076512801d120a007c37084e6803f00741848019000628845128905041e04f42bb801f0072120448b40398002289200fc00314420064107813d044a0a540db8a250dc2007400f83a1011a262c4828a07036609545b0878b19be33344c7814c803f289400f8a230006288400e83090eaa00643ed8905027a0cf400040339c1e37ac6fd8058804f2aa43c58cb2803f00745128be9131624140018a2100320894107813d0dc2007c017817b004e24145a840279472289c26f85ad047a09b412d828d11e620c407b8b2300922b2a00fc003144204f400c820f0aee2894370801d0a4e00cc3ed8be91316241414481b304e60f7c240824511e628e446880f7055e0bb449780fd1062031a00ec015000628841078a25003a213c3708369025a006400a8a2500062884107813d03be08941238527052a0abc2d6821313b6288c503897f12e900760018a21003200cc00a8225144a149c3ed801f14461d5412e83e30072243c488801d0082023404083a1173200dc03780270111010600c81df003e288c1f1803b04ba2ccc0018a21042608942e883b1055d00e600f8a2307c609745128039010202841b64039803e288c1f1803b04ba2ccc0018a21003200cc3ed807b0426289429381250ba2000410788d906920c6c44082af01c2209200fc003144200643ed85270066083c020808d0742007c00e8037005e10f200fc3a1000628841078019044a007c04687db0a4e00cc09e8383037600dc017857702f2067401c80e3176101060018a2100321f6c2938033041e04f402081df11f2011c0018a21003208942938993002a289419a83b70595011e51c81790b5a00bc1c64041944a000c5108019024a083c09e8383037628e44a2800080730e84107801b010a03d444f832507ce0274373819102fe2ac201bc28903662dda00ec0190a4e04944d181df144a244448788fb002a000c510822509f607dc1f28175012a167409c8a4101b6078200ac01d002a00dc1eb8366802b2894370801d120a139c00a4037944a1b8448284e6802b289400e8be9131624140018a2100320894107813d052a06e45f5854d0a8622dc37083d718a22aec51c88d10cc60454442825b010614242828579180234244b78969006e281c132824d0782005201bc0031442083c09e8a25005e16340bc811317e21c3438782fd04fa09fa00ec0190f7e00640018a21044a083c09e8295003a288c01d8a4707b2084c24e81008043212c3b5401f833203ca00ec01f0032149c18e801d011a0dfc1d08391072609e4202898e803b0064293800314420894107813d052a22dc512803713a6007401b8a250dc2139a00ec90f03be264c47c8021003a202a010ca39004205e201bc3d7063a0064293800314420894107813d052a077c01b80190006288409e84f517d500de51c8339004316b401789db140d007e0018a2100320894107813d052a008451286e1003e0dfc4728a25063a0f5c51489d310961dac440898e803f00640018a21044a083c09e82950372007c00c8003144204f427a8bea803f2ee409e820f147216b41eb831d0a4e077c4ed801f06710086511803b148e0f64109849d0201007e01785ba803b1a2c3448c1f0ca5006600c8021144a24141ab8959003e00dc04086e113ee300c3d7850907422d945b08263007228a41f383dd000628842b4801d05760c244e6813d097609dc02780470332067402089f10a962fc428780750321011e0b389591442083c0bc84310c9e1e84023404f8032289448289f70c32218c4328b8c808f0d7c3984041845608740be8a3e807325b432a8230806f289400c890506ae1b844fb8c030f5e14242b480031442083c09e80370042289400c8b5d12b100de51688c311a1007e0108a25003224141ab89f70c321b8460187af0a1215a40018a21041e04f401d83e302060ce200cc02100322ee451286e10006288400f85cb0236139c48789110b2a0aec24b8a93164e0a5c01c82bf000628842e5811b0b2a0aec13b8593144a04841c3807f19821b4c04f8036807323840fa401f8032289437085291661006e0408aaf00be28a200cc0210976289437080031442083c09e895904ee00e400c88fb121e244452084dd003e000c510820f027a289400d8a39066a0aea00fc4df008228940018a21003e0aec54980b4808316b4157811f076a0bb42718303060a14a4284850705aa0b6416f821d12562a241ef834b064a0a240328394803300e40108277144a000c510838300820f7c00c8047064a218c02a801f074228a415d83e511c2191c175806b009e0bcc65d828880d7)))) (q (q (ReplayFast.packedGroup 6 0x2e9c58d821d156a17d40be8baf004a2bc46bc807901ee2ef441a8039162e36346658a3305ba31840b1408b92c6027c53a405f80be004463b800719462a6c6a18d2d184a288c0c287a919da17d40398ba71bce36a42b88d890df61c74005842310ee05f45d78df7172e2c6c10e802314662b1c07b8bbd106a00e458b8d8d02ca20643f58c6102c501ce029800714461e84693833711c209e42fb883112f2083c4b885290816057c00d87dd064a005a02fca231326289447d88230cfe0282029c6e11449001e02980b91446001c33d805317e61b6c02f8a2480a7001c0088a231a5a09dc02980731bce289436d8c250e3a31dc0058b97030a007445086c715361004045821d156a21c45d384551bee15c46c48da9005214a45988d7917ba2ebc0998bbd01ee29b416e8c610399027e306860f0699022e02786db0f2619ec305846303f20cc410c87770a3e102c21a868713ae19742688731172a219443181a11222194430d81cb0b5a22d422287fb13362552039c67b17062892029c0070022288c0298277000e29443248529064a083c5b78ab702bd014e5128217095a09dc36d87930cf62d7c305846303f20cc40fb867d0432123c4b8863f09be014c26f81f70c16101458988b517b20f94556853d1452142453e807d08be16b400d82b710060b3c5da4053813e14a421a80530156020433d846304321b6c487891100e60c9450b8aaf0e1204342f681ca80e7182c1ca8a2900e60f9444f808b160902ae4018c0b0d0d014e29486db14de345c32881db1296014c1a6409f89be09dc22f838f03a2027a045c03d15dd001e51286e10356001c02f80b8800f06ac22a8a250dc2379c6968011184a1c7463b800b1946108c2b88d891b5237dc05e8007174e0d0c0c188a119da21c40458529166235e45ee8baf02662ef407b8a6d004631844d7408b83562894370802880bf10044fb890518060c6410788c30bca25c415481de8053100413b80290116083c20585ad1436112459584b7094e02ac0de83b51a3204641a2833f00bd02ae25384b7041e09dc2008b6f14e621e41cf839b093602a4055874301ea2ca412041bd8a0a141c1a083470f01001e6fb84551bce328c5118d2d0022001c60981f71af2309438e8c770016108c2b88d891b5200740c288a119da21c45ee8baf02662ef407b8c610379001e3d086e10cce0c84334896d0596157c21589851322244446b861509ee275c32e86cb000d02f60d58217080206ac2f2820f12e20aa424780bd03bf057c20581de8357288c4b28475144a1b8447d89d1003206ac62a407588ea01d20fac6670c3e335a05fc6e1131a24144fb81f50a5a2b3c30c80bf0e06218c3228b18843b2e9c1a18c25163602d205ec081017902d605a8ab9198504162008277095a2adc0828028842f25c42f2848f02b21004154820f0816057c04e826f18f2043c3788b390a060f7450540bd81c60c6405e8c1883b300f436e826e839b2a6c52540fd81ba03f4196418d865210041c5850f16522ac4517818d01b9063e0ec81d7039a1e840c742158f4228d2109cd890ae2331a077ca2510b603ba108c61f051626c463a411591c204520fbc84f19a907d63d08af683c31b0c159865e83bf027463c41d187ca2b6a0e7c7e9104d071e1f18a2501020e843618b990ed506f653681bd004507061f18d57036a0ae433541bd8c4e26ba0ddca93170906e64cb82bf0b7e06cc06b41b1918213ea0d7c2310cd2263432240bf8cee19fc05f41ab944a06f43768c2a8343022c3fe40d1907e0342056ca250e9602b20cfcd07144a2414604825f09b21e42056ca25120a27440568a25181230aa0cec7eb0251066e424826a830b06144244183830621220cccbaf177a04ca0cac905144906464828000825318d40944133906a0b1c09940499a8601220bfc8df0c6104ce0bf8133033505ee2b8817a831f26dc15e86430e6906163cd835d0039060e1a18bfd15a504ce7078132830334e4469417f9c2e09820beca0d10f905ee35a888682eb074437f416799a21bfa0b2cce31afd04361628a1c81bf142448f80de810f04340434017802e0dea0b1ca131495047e08f8a228113150c0444157836e33920a6c223144101b60368a2282870e840d0410d821a219a09fc437062d04f6676831f062d04e64c88694826f34c41cc412d986e30e40d581b0824b11e408441218eca289200aca2513a61b8400a411f853a10b2077ca2513f21b84077410d821a007208dc49d0b3904565808ce8820b022c22f410394163462031cb8f00590176031805c81fb025c5e440f79b1215c44ea40f5845e087c19486c881e723ec67540ef944a03bc3d2408d8a4e02341d08c6917562f62077cad90ed50386512834d0705031e1ba85ba817f2c7c51240b9944a2e444fb8753120a19dc27b8618816b074463f40b385b6006a01ccdf708aa225401c40ad8cee0b0a050ca250dc2274423a8c2a813f22d460c8aa2813b0c8c4df408987aa084451e4087835e1b446458c1302c901fe2f4873b172901ee6c4857102c501d65f9867f17c901ae26389ea80cb15c43a7405d80ba05e202cc2d708d5015637a8558809f19ec4af898512a9012633a8d7c808f264c33486cc8083089c34e40399bce11541dd4027932623ec4b3851a80431e34285401f8b721afa00ec79b0765006e1be82ae8033) (q (ReplayFast.packedGroup 6 0x52c088808c80df049c37083e3185623dc05086c3010213ba035caef0cce2052004c0b5144a001c1408d271326238430f8b9d00d600442e08993144a001c0398669001201dc48789110dc21e84037823b1366179a03bc007091a00442e08a2518a6264c140866911221b843d08047136e08ec2d8868d0d22078411f40739326314c095820f0076052c043848100e501ae235819100021fd4487891103762a4c17a88b50fc60a1c14281408013001c2468011144a07d400487db04ba349c13c8c53013e1d242938077140e0a2410d82eb02b6048c0ff806b08ee10fa03bc007091a004451281f500121f6c013815904ba264c5ce8d2704f2314c3a48527140e0a24175815b024601ac21f847b00ee026205ac00707c6289442d86e1150203bc284820f0076127401c87c4815b083c20581888157025406d409f8fb61d243ac4099909a2aac251406b8c3e23842e0806b022a135c58081d70ab62a4c108803d059102360b9829304ae1f12009c49304ba166c1f1820f007619ac14f82990116004c2058c7881170a7c1f1866b094201f406180e5036631f2043c8ef021220c45ce40758c0e0974249807d06c627bc250407380761284685820080d723840358b01136101ae47085c10a8e265c2fd89c5103a02642a7405f80be008a032c28f0249017e54d81e8809731dc6614021974e2a6c3b3401790fe13b2003c0071446289400b86e910b600840038a25002e216c01288d911610086027867b02420084307860d0cb5008645887d5118e301c2644017800e0c246518007144a216c5118021002e2df446e80bb0e2a18141a685cf0fda017a00bca9b174e00445118d2d000e28946fb80f308aa309442d801d0336108c4248de71b522e5c0258011041e102c5118d2d000e28946fb80f308aa005c1138b5510b61b844fc892b076a08245c984950936148c28881dc8097350c37d81b109f613cc43b8d79117e231c609817519da01e42fa804b146603c461b8c390db21b5437081390cb9005e612885b003a066c211884901e6379c6d48c7711421c7437089f917720e0c676807f1af2243c488887118462e5c5d38b1b153602d4011888314da005c37d804a802f2e5c612863511b213cc00b8c1300d5012e0bd8ccb0095017e2e08993016e2e2a029cb9308bd012e03281988073039407182088043123c1078007144a07ec42d89f90dc224ac205863707ca13ea003c0110042014c51180070072289449a804b00be052c5f48025041e089c04a89970dd21f6c0ca86f90cf627fc03a807305d606fc325811308ca163409a83650366140c3c580cf09be2d0431987ed19ed01d63ed82bf0b4600f43fd86dd195622cc67b828904ca1d7a039c095132e245427b8b0513821fb4068405f932e182c2e084e50a2a187c5ce89c50fde072a029c0070042288c01c8053044e28940c88af3036e1b8c103814b17d2083c4cb80950fb6065437c848100be19dc325862902261194281858d026a281c0d98365019e092c3c586c509be170c06b405f8042288c0038039044e28940c88af30df206540db86e30322052c5f4820f012a27dc19381d50392300427b8cb30372159c0bb811102bd014e5128021144600440ca807300ea001c01081951446289437c88c30fb6014c10782eb0cee1bac3258629072e09ba029c0211446289437c80070fb6017c27b87150c3e014c03740759a4e0cdc2e088e10c3e1f64416882b18aa25a43f98aef033d01ce0c88a2480a72634029405f857e076457740538b82238440787d9039d00e60108a2317e619fc05640379326259447d89d11842068c62e8af30cfe1b8c61540219446001c2938df70fb634b40088c25004200dc0608006806f350c37d899309e6304c107801d1092066c51280f300022a6c04a890f122211540ab80370a4e349c19b8a9304f220c4205808d007100de5d38b97081605d4363887700a6328c33d8b6903860c3c2ce815f190e00dc5c782bf005e16346558b450d1e05a454e83470c6d014e51180f31bce13cc60986010df6350c2b88d891a5a36a40ba8ced0bea05f45d78133177a03dc5638a3318c2021a01cc11d0035008600385270fb6288c0298a25132600843c98c21011602540ab8159091e083c0a58025081625c4187815f006e00bc21e8b45113e32ac2128a9901aa03a41368505007100860108993000e149c113809500be349c13c8a5f15e611dc4da405f94be2bcc2a5854108ee074c21f844704f20ff46228575080a2a3a01cc4a314c1008601880078042001c0c88a24800f37dc51180070df6350c6968011184a1c7463b800b1326008400e884911421b1c43b85711b1236a454d8a2501e600046f3890f1222115401c8ca30cf6255467e8b971af22f745d78133177a03dc03c8ab5043a0cdc3f68aea8073288c07984551bce2a6c6fb86fb1a8634b4612871d00161b1c43b85711b1236a467685f502fa2ebc0998bbd01ee01e45638d79146607dc0118b9704390086511803900a605fc02f8a250df21f3448289f718063004107814b12e2123c2b48cdb09b22734205815f19562ab41da8b61007a0f942b382630e7e1f3c0108af680bf288c01c8075144900e6008800714461bec6a18c250e3a31dc00585711b1234b46d48df700be2e5c00e81851536228436388770072288c02f8c21144900e66f38073144a) (ReplayFast.packedGroup 6 0x9633d89cd009e04e45b48787099207aa00ec3d70985004e09c89cd0dc21e845498a711176275c382898512be188c235400d800a00340034009800e00141488a22800b0014004867b132628940098c2103861b84107800707ae0c7447883f90816007449d818b1222011c02d401d83c60fe415582ad12e2077a002c0090cf6264c51280131842070c370820f000e26b41eb8005000e00245128013184200940f1814b041e19ec4c981c30f261b844b1863f0412216c0cb40059276062c487891103c6102c2ce86370b5a0abc28481970a0600144308519022626dc48d85bf0bba1fcc3d14013800e00244c9867b1446127401d83d9041e00ac2cb889f010a120c036811f01ca31e2004c20f000e004401886810aee31dc3348c1301da19dc33f80270df6328c51286e10e3a264c6a18c2509ee0074424841d158a21dc67680430172347c6f380091b1200042b8831d07f2243c1a68a9706320b5c0288d2d0bea01840be89d319ea285c5d38a9d10a22cd4661802314662b1c07b8839002601ec0b288190fd631846674061800e00440188669004e264c51280431a3e083c34080ed0aee00241fc831d152e19fc000834d05ae014469685711b12379c05c8ca3184a00744248ac519da1bec6a1841d10ee31dc38e8d7917ba01e407b8839002601ec6658a33004631844d740098dc21ccc00440438cfe289433b84f7000e1b84107894f00c2028418e83f9091e102c02d4031804e28943708993041e001c1eb831d07f2010c01881c300ca001c1fc820f1326009c1eb8a25008600c418e8319038623c415582ad0b3a077a032c95500022444023840b00b7167418c8a7308b21092023c8ab115e1eac27b404391f63172018ca2513f21b8442d81c3006100de42d80319256045a013c007004e36245128a2301a600ec1ec8d2f19461b8438e80111326350c1078c25063a15c4015806d093a02243aa811f04ba1edc5f1866b07f231dc67381911bce167463085d103820fac5ce88770f522e9c67683430bea26bc0be802314662b1c07b883900d601ec6658d7913a6213c50b8a73153a0ea4188805b0b660cb41b181028057288c003825d0871009e5128a230076001c1ec86e11326083c4fc806d093a047c12e87b7107a2f8c335807f0bfa009c4c9891b041e03b45c782d701c1009e01387330cd21a044c382bd1a122cb400280690b65009e51289f900221b8403f8993107a09d43e882bc803f01ec1528012801b003459b40139bee379c22a8835062500263708008801f27e437085f1031d00264fc807f139d001e0078a25001219ec16087cd000e00440078a2500121bcc01d83e3041e124c58781130c9e265c3c985c9003e052c05886e90256097404582cd00ce239c23e8005020e26dc0fe870e801f0044004867b000e00ec1078a250dd2264c24e801313a6213c0158a25002600240a58007093a00ec107800f165a213c37489d30ba613a45df84eb121e33f429483e5010a331444d81010b5a09b4013402b927623242cb890f1222233c1f18a1713be02143e28cc50d3216b409587930056124444d81110b3605240d3825305121b0416b8a1080570964136802a804f11ec224400f801e004e004867b1326001c1f1803b041e19ac5128031000e009c095800907c600ec107866b144a12740a580250b922cb41d6808b021204bc0338b87002500c649d8597121e244408d88cf113e181c205815f015a12441a3801b07c214141868a9d0a422ca2013c009144a1dd401380090eea009418740279276243c4888b69061d003e51280090eea0044187860d0c1e0d34394886313a61ba402383a70f72176c15e4009804e02e40138007041e003c0048ba7016a328c51280110062010c47d80368087289405a8027000100c63908c2503060d0c54d8d8901a636a46bc857112b2030463080f318ee1ea44d78de70e3a33b4011887317ba2ebc0358bbd01ee20040c089dd0fd5009e003800f016a28940138905131a052c149803b041e0f8c4ac81090cd629d40588478804f0a4c246825d029e041425685290dc229440e385ad14de140c17c80a7055d003e0088009174e02d45128ca3000e083c018800f016a009a018cce7006e06446738de7093a00ec6a18c2503060d0c6c48da91af20f8c2b8866b0b3a31840da8c85027a33b45ee8baf00d62ef407b816f100217d4697856318262e5c01840378c0e102c1b181888063322c02f4027944a052c003803b041e0f8c3358031000e0f8c512849d041e009c3038cc506c618da018c12b0b9202c4018848100ea305462d403182122e1c033812f0025003e003803b07c6083c05a800f0256052c058808b021219ac2e48067025e2e1c009c0070e920f8c01d8b2f041e19ac0a58a25113e120c1448b7b01960334062803701fe1b9c0de8042801f001c51280270cd20f8c107803b0cd6097424e89930b361d240098b2f021216845a788310346243c241815f0c0e331463c8043057e003c1998509068e13dc2608b62801300c40048a25000e0f8c107803b12b203cc08d806500620024279895880cb04ac04d848300c901ae6fb8455026500c6003848d00120f8c03980110012001c24683e304ba01ac512806f002200240d7803080df02fc37087a104ee01bc488894b069a13dc29980830b821b0c2868a17182d01ce5f0820f0076))) (q (q (ReplayFast.packedGroup 6 0x149c3ed85bb023a0b945c7834b005a02ca012c007000a2894007800d0aaa0f5c1fa831d012600ac4fc802319de28a4138820f04ee15342a184dd004a0de41c5853d00fa2e3c144802f092a2ca41d280dd03de087c022810b17da01c400d402f8512043c0aa8c788057001c18e83d7000a28940078a29041e15342a1802913f2228c32884fd02d630fc2d6402984e2149c0ab87db0b76014c5048062804b001c00783f504ee00142a68543015e10fc224845f0ca205ac02280fc8047003400380050aaa158a005c2710015004e512885b00aa1b841c18a89121e004a005ccef001500860f98178802f213c512400f944a003c00b867f0cee13da00bc00d000e00142aa8a251326003c4a889551222011a007c00d000e00142aa8a250022309438e86e1001e005c5d38a9b0686009401d8035005e00844e98d13142e243c696819b144a158c609885103060fe46c489931a3e379c37d8d43063a15c41b98029079219ec31d816719460b5c676813f018e17d463b817d1986008c5198ac701ee20e4035807b02ca100c40c4021800e00145128555002200342b18025007634b40178035184a005c5d383430336304c4288183001e0fe46c486e10e3a264c68f8de70df6350c2a685431af20c742b880290cf6328c0108423073e0e6c43b812d17ba059c676807901ee20e4035807b19960f3451983df0046002c02540298386016a012c007000a28942aa800d041e264c68f854d0a860f5c0128007000a15540068563041e15342a180290d0219ec0bc8ca30042050c0d68329034a137a014c00f000e0c740028a250aaa00341fc86e1041e264c68f81c30816016a010cd79001e15c4003831d002230940028a250aaa00342b18c13002e2e9c428818306860fe454d8d890e3a264c68f8de70dce02546308c770f5204f44d78ced17ba008c0b780f7107201ac03d80490fd62e5c0b140178022264c47f800f000e00145128555001a00a40038005144a1554008800d0ac6005c01d8d2d005e00d44c98d1f001e0c741eb8a291af215c46c486e10e3a304c1a88de70df6350c612802b0cf6328c1fc805b093e05b42358c3705ae2574063884918ee09443d48601198621dc676802317ba01e4010402b8b5a1e840e18bbb0b3a08242818b070a1224ac089808313c9008651980f7199620e403d806a802f003c003831d000a28943708555001a158c10789931a3e15342a183f900421a040bc80170dce032444f40218dc2264c68f81c30816016a00bc143035a0ca424a805a801f001c0028a250dc21554006820f1326347c00a81e713f2142430c83d7063a15a41b5801713f21b844c987a10b8203ac0078a0104f215fc293840b023a239a00bc017007600f401a802f110a08242d682fb0222127c06f88470f62002c03f84cc802f001c002801507ae0c741b58a25121e27e43708555001a158c107899300561a0431d81790bde005c11385271226008405580e7023a06945f6837703c9005e03f8b950e721c4443d86a90d4e005a015c007000a28942aa800d07ae264c68f89f90dc2083c0e18036805333d44878000804b1f1c3e2836306c205ac68c40218a4e010404a83f9026d007e38e8011184a0b745cb8020801b001c00283cd0ea9002e04785ba80131d0c10f8c80800b289400680250012002c002867b0dc21e4c13b8325000e0fd4107884f07ae2cdc15382a1127e171c514801f000e001433d80890f261b8445789630ee22194431827707ea083c01482eb028a043c552803d113e05e40b880c901aa1254576852119e500a60028007166e0a8415383d70cf61b843c98277041e282423f807d007a009c0e58c8f0e0e1bf4401813b0485007e20585ad003e02241eb827707ea01f4048861d19a6027458381f1026214844fd8205074a0b4c0f6401f941231e424f89c9113a13f41ce8248803b113c0158a2e8017328c5128009064a001c00283f5041e213c43188650c760f5c59b82a50ea60a8413b8a29011200745128009004a001c427800510c60044432863b166e171c6f38c25001a1c7463b800b052234b421182a50ea615c46bc8d89003e28940048025000e0f5c002886500fa0a9410780270001007e5d38a9b0686060c63087a9135e33b4011887114da2f7407b8839003e04a43f58b97149500765048b8f0472080c052844f0056082c1168030801300940048043000a001c32482770c4219ec51283f50dc2083c1eb831d166e09c4153801d0632102c5048c790052127c29489c9177e24ac22e889c808728940038005004a0fd43708009041e0f5c18e8b37054a0a8405c808904ee0c6400e8b8f04722824101820b014a08b4227802b00630ca45178b53060e0c0c168889c803b09dc152809301120c741fa809d19a60e7c2948521125600740c980388057129c22684fc804f243c488810d1549009651286e100120014003885b150204840138afd121e24445668024804f001c18e8a2500120034003800510b61b845408383121e24444e88309159a004c5dc827101120f5c284820f07f611745148277004e00141848277144a001c42d86e1150214245dc83d708ba022403e853d003a0de41cf839b0922039c3a180ae804f2e3c50482390406082c05180a5045a009c3348177092a102c0c68152804f0c2413b8a250dc22a044e88509081618dc44e849f1391) (ReplayFast.packedGroup 5 0x2c01a800d0026013400a835506c22f2c061843b01f203ec00e400d801600d40038005144a0f5c00783f5063a00244e9820f04ee15342a186e1001a14a44d2844906b205ac061400d802e1daa005c00d000e00145128555001e0fd418e80930012274c01180111336002c02686e1002a29f41aa83191796082450b849f10ae11aa009c55d005500460038a25001e0fd418e8009002a0c642d686e104ee11242948b308013008c1078007001e0fd4002854d0a860f5c0098021004a002401a804501ca009c0f980d88013001c00285430a9a003c0108025001200446128025174e0d0c0cd81830026003c06087a918ee001c38e802318262144010899b1b1200340028a250aaa024c6f385711af20f2408d859d198634b424f8ab5003e1b1c4aa887314da19ec5ee80f7194620e40358c61005201ea004c4a7063a0f5c51482af0036221418182db0a0a0022014cccf033900960108013001e001c00283d704e2008c107854d0a86009401a8027028a052423f4025801a001c0028a250aaa0f5c00783f5063a024c51485ad0042266c1388023041e09dc3708029000e003c011800d000a28942aa83d7063a024c514802100561b844cd8271041e04442ce849f08d6255416b85eb0d02009450d8529172a1cfc26a816d0bb214ca014c3b5160e137c00d850900fa269416d82d10ed62e3c1a5802f10ca175a013c3f500ba05e40d681a900ce2f2c207850f0e850096054811919f605e2010c013000e0c741eb800d000a28942aa800f07ea024c51482710046083c13b854d0a861b840168007001e00141fa8277041e00841e680350636009444f4021800e003c0068005144a15541eb831d012628a401487a10dc200842948277002609c410785ad09fa194410a872b012e2f3c1ce84df113a1674461834d057e0a2403e8026805b33bc016804501ca0cb43da81f303de0a2401787cb092a194407a402d99de0c741eb8a2904ee1374138820f07ea16b427e8651005a2c1c26f807d0d922e3c144822f0f26029414a402d8ca209dc2ce8119092a2ca407a8b10804b00fc17b4021800e003c0118005144a0f5c1fa831d145200a4009820f04ee15342a180af08922a544b9845f089a05ac19481ad0e7e00d401082408027001c18e83d7001a00145128555001e0fd40498a2904e215342a18025094e00ac0168025000e0c741eb800d000a15540078a290056004a016c6e119de00b40728045065a15b406e87b503e607bc04b828916ce13b2016c02d0a1e0de41c5843b0a7a0e9403e81f303de1f2c144402d944a266c2d68a1b005a1424544402d876a082408c849f00b20a22015c27104ee)) (q (ReplayFast.packedGroup 4 0x3e0018c1c801b0b84000c0011439000e0018a2480172d0c5124009921e2892002c9111449000e50e80030002287a001ca2115921df40c38a210cf6328463089f7143a287c0018c2507d610245648a21001232146768b97063e1df400286fb0e3a1e4c4fc8529100a0d6c3fb82e1029a2e9c306856b0816002c439800d13f214a4431832511521f0418087dd12e2057a006c05712e20034696803b0c0e0f8c0b081890f8a006c1a383a8801b04146a185711b12220c0be8a33158e03dc0068b271af100366fb80571bce25c422a810510720dcc6a18da914662ef46658835042600ca005cc1300bd000e0008003144100261a1820d174d00160028001144219ec46288c9093e1b6c3c980090edd00160008a210f261b6c51184930cf60014192876f0c92002610c8a2300760014420889f068e00e2003c6db173d001600280011442071436d877d164d00160008a210cf61d5436d83ab0efa07140048a23000228843c986db0ede086414c829f150e001400340098cb62892003c25d07c60004510840900761e4c36d876f0fee21040ae807d028e00ba002ca230002288401d86db09120bac5b480188003001c0028a25001224142aa8001000e00145128009120a15541e8885f10c22e32004c0090046083c003800f04ee00142a6854307ae) (ReplayFast.packedGroup 1 0x50f80011442004433d800d000a003c003800b0012000a008c0011442183c00640098e0e0542002c009000a2da4006c67b001a287a001c0030c21))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080084000080800010000000000400a400a000000010200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080084000080800010000000000400a400a000000010200084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000080800010000000000400a400a000000010200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 85, 87, 98, 101, 103, 114, 156, 175, 183, 202, 207, 219, 235, 250] 0x4000800080084000080800010000000000400a400a000000010200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)

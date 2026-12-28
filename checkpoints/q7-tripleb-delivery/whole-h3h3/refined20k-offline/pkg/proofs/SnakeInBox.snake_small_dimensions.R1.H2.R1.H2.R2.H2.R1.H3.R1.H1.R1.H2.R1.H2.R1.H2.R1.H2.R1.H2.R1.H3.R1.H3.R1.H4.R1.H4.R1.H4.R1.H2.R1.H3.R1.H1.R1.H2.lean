import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d439835) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea15429845) (leaf 0x10f1fb)) (.fork (leaf 0x1622b448831) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5382f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15e2444788b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x202304588a1)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233448851)) (.fork (leaf 0x12622c41803) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x114a27)) (.fork (leaf 0x1ca2b452825) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c698cb)) (.fork (leaf 0x1aa2644a893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x19a2b44688b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x63e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3783f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436851) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(finish h)⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021e43a839) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1822844e899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10915d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d42a835) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2444688b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d459893) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c66851)) (.fork (leaf 0x1021f43685d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12222408809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4c821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4788b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa25449815) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1538f6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc70881)) (.fork (leaf 0x1762dc59893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043f861) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x109147) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a625c49883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15787e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846e8a1)) (.fork (leaf 0x17627c4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x10d18f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc59837) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be2844f897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15229c52889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a899) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e636c69853)) (.fork (leaf 0x1962ac45883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1141fb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x16629c51883) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c69897)) (.fork (leaf 0x19e27c4888f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x85)) (.fork (leaf 0x1e62ec59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2744681d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2744a893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe15c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644a889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10e1c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba35462855)) (.fork (leaf 0x19a2744888d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62d459893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043f87d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c428831) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16625449883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1887092ac)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1422744c821) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4780f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc598a7) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b635c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc4c839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x13225c4a889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d42a835) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea35469895)) (.fork (leaf 0x15a2744688b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bd)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e639c718c3)) (.fork (leaf 0x17a2744d895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15222414809)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x10a16d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844f891) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x13e23c4580f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6604c)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e859) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6588f)) (.fork (leaf 0xee1cc33837) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762bc5588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44680d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f470881)) (.fork (leaf 0x1762dc59833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca1d432845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1101ef)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629451883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12223c46889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17e2844f88f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1822c456831) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x121812))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722a453889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be2844f81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456831) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224447889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12620c09803)) (.fork (leaf 0x17e2dc59837) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1161ef)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3646a895)) (.fork (leaf 0x15a2744888d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c436831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x116a2b)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1c22844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc56831) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21d439865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b899) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1942a835) (leaf 0x122814))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2444688b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bb)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e639471863)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c2344678c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1322240c809)) (.fork (leaf 0x17e2dc53837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0x10616d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x5702e)) (.fork (leaf 0x1ea2d459835) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x17def42a6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10aa13) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2744680d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466851)) (.fork (leaf 0x2022043f841) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c698cb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227448821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b899)) (.fork (leaf 0x11518f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14227c4b81f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b635c69853)) (.fork (leaf 0x13623445883) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1622a453889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d432855) (leaf 0xced96242))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c63867)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66891)) (.fork (leaf 0x104a07) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1662ac51883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23646a899)) (.fork (leaf 0x16224446889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c6388f)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7)) (.fork (leaf 0x1722d459835) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19a2b44888d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0x2022043f879) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1da344668cb)) (.fork (leaf 0xee1d439863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a625449883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239454869)) (.fork (leaf 0x1822844e891) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc59897) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4d897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xc217c2781f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422644b889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39857) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2744688b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19222424809)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619431843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c48821) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x6704e)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842e851) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc5582b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3544a855)) (.fork (leaf 0x13e2444788b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca1d432825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234466851)) (.fork (leaf 0x20220438861) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1be2844f88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc2a835) (leaf 0x121892))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea63468c510d1d0e963d0879f0399063e0c78baa87431f6c63787d2871b18a41c1ca2713d50dfe3ae8c630ebd0df64a18945177d0dee4468b2f14dd0de644088f686ef25dc50f89f086eb26040e6436f975e0cfc60b833a867f0cfc5d743658f362eca198c27904ad0cb6212849286570bc417681c4863f2eac0a384bb04c50b9e17a82e6863b2d543e8431b8de6073218ccbab0de21d72188c1a304ad0c3e1f083dd03a10b9638782e4861b06245d54309926e31dc49d430797662c7c6438b1a85ff293452781cc85ef251c4a081d285d32d445d942e785e60712172c6f1149e1b32171cbab0ece317c3b042e18202040c0e842df92722eba16ec3450696074216dd04120a109f613e8eae85b309f475642d784fa3aaa16ac27d1d5108961128dc6859708946e242c5844a370a15fc2251b8108c61188db8856308c46db42a7846236d2152c2311b6508ee11d8d9a854708ec6cc42a18476365a14fc23b1b29002e0058d8a8497092c69c429d849634da14dc24b1a690a5e1258d32823f047c689423f847e340a14ac23f1a0109161228cf484bb0914679422b99ca09741158cd685270974669429197460afa098cba302610a3e4f48c7f13d90a361778496851725dc50f89e685132ebc25c82d3066d0a1e35586ad177d0a164448aa514e501a603481c485073b1c764828191560b545d7427d9d460004752427792b225745df4263830a2eaa124c1e5130a01fc03b423d86da0f7416283d48117342c0458d0c8477363c0f38d90846336b437b8dae845337246e5822782d21c545d542259b7607bc6de42139afa35ec5f9400b801635dc6b38225001608cc1258d77042634a469c8d4b0016092c08f8d77042635e46b08d471a6e098c69242259a7a2fc469f42139ace346c5f38d1c801709dc113824b1a7608cc69682491a3208fc684823d044a08a4118823b0426002c827904d1931002e0058ca68427084c65a423b847632fa118c231199908a61148cdc844b0894676423d847a33ea113c24b0466047c11f82451a9e354469f8d391a5234ac68e8d151a0633d413e822b044e335466b8cd1198a0484661427d99ca1a146704277849608cc08f8d6504c2352c69c8d2b04c7344c6858bdf1a19098669e8bed1a7d097612e8cc103aa330a12ec2271989092e69781eb1a6108ce08f82491a2d047e125825d046608ac1138ce719d2338466a8cd719a2331408f8cc284bb091467b424b847e3412124c249048a08f467c4249847e341a122ccef000633c211fccfd03ca33fa11ec225046633aa112c229044a336a114c2310452332a118c23b046232f211dc23b047a41348258c96847b002c652423b842632ca119c22504563362112c229044a3322114c231045232ea118c2310466412c8248c948467002c6514231842632c2115c225044e331a112c229044a32e2114c229045641248238c928457002c6504229842632ba113c225196e089c11490452086323a114c00b1939089e1098caa844b08941139047208a3242113c00b193d08966568213974e32a2005cba3193500260048c39001507f60048c37001507ee0048c35001507e60048c33001507d60048c290015001e0048c0f001500160028bcf000d07be0028bcd000d07ae0028bcb000d000e0028bc9000d00060008bc70005079e0008bc5000507960008bc3000507560008bc10005074e5d48ba5177507465d38ba3177107365d28ba9176d07165d18ba71769070e0058ba1001107060058b9f001106fe0058b9b001106f651a800a8377230c00341b79182001a0dac8bd000d06c645d8006835322dc00341a79166001a0c3c8b1000d05f6439800282f721b400141798e16001a0b8c709000d0576383800682b71c1400341598dfe001a0abc6c50005055630f800682a7187400341518c36001a0a7c617000d053630980068297184400341498c1e001a09dc60d000d04de2e68006826b172c00341338b82001a095c5bf000d04962c280028247160c00141218af6000a08fc5790005047600385770009046e00385750009046600385730009045e00385710009044e003856f00090436003856d0009042e001856b000104260018569000103fe0018567000103e60018565000103d60018563000103ce0018561000103c62a7800881df153400440ed8a660022075c531001103a6296800881c3135400440df89a60022069c4d100110336267800881970ba400240c985ce0012063c2e5000903061718004816b0b7400240b185b60012057c2a7000102b6152800081570a8c00040a985420002053c29f0001029614d800081470a5c00440a18526002204fc291001102760ae8004812f056c002408d82b2001203dc157000901d60aa800480e7054c002407182a20012036c14f000901ae092800080d3048c0004067823a0002032c11b0001018e058800480c302bc002405f815a001202ec0ab0009016e0548004807f029c002403b814a001201cc06d000900ce0358004806301a4002402f80ce0012016c061000900ae02f800480530174002402780b60012012c02f0001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xafc1418ed0857f13dc76f42a789ea3bb2152c2a5054e0a0c76742a789ee3b72152c4f51dd50a7e14f82a505063b32152c4f71db50a7e27a8ee884fb09f414f85171d250a7e27c8ea0852f0b6414b85171d210a5e27c8e9e852b0b5c14a85171d1d0a5627c8e9c85270b5414985171d190a4e27c8e9a845308a416280bb1b4a0a9a114c2291ba1097612e82bf054a0a7c6d1425d8452373a045c29709ce022c14a825d052613ea248cfef09863fc2034cbb116f2124424b816f00d1162600088d1114a21da03ec1e500fa01da26ec00109b913660ea84d8886b079c21a458783ca026c03b44c5898a2eca2c2c1f5138e28f22c1c1e500fe0dc403b431986322eaa1f7c1e507dd0c4612f831085cb079c172448d891a2ec22c0c3d318320f52272c0c303ca02641b881af09c915fe4f48c5513e115f61278bfd04a502ce0f580b28af71d845d545798ece2eaa2bbc763175515d63b28baa8ae7000443b457183f62da22a5c933175d07f60fe854a85530004154456f800617422b6c8ff175915ae47e8bac86130c245d7412783ce049a211c1f5084515a60f7870c8acf079403b432186422eb22b2c1d50069062e0c58baa85d70014175415f83de057a037c00300dd125624a8bb0891f123c5d8449389262ec22b1c49117610a660f386cc800f001c14c433986722eba194c32917590c9e1938bac86470c8c5d64561892e2ec22afc8f51759157647b8bac8ab707f45c7455991f62eb21a0c341175d0cde19b8bae8aaf2c6c5d94555963e2eca2a9c009172d154658b8bb28a9f2c845d9454d963a2eca2a4cb19176514c60f285da854300242a942459586133c5374043808616745d640bb854202ec6c28d7b0d4635f211fcd3d0c8a34fa05dc2451ace14c405d823f1ab2350414b84e701160a5412e84fb0526333c5e98cd0817734f405d8d3e8a8f0be417d81c48a872ecc5a9879b09a915064f38c7d13d914f66fd87731bf914ee21881c48a6f002429f85528a6b271c4e58bbe89f713ec6714245848a35ba277c4ef202914ce27790128a6309146b8408b8116343a273c4e71a3d14be3af8baa8a5b23e45d6452b83ba2fdc0f045219e3a0d3478f451f9c9a1f9c727451d9ec226dc7b1451b9c9a1fb47274519940611944f488cf0399145e74488551d0d145672d8e4d181a393a288cf1d12923c7a192c3251759143e000836d09b9130e2618ad7175d14365d6832917a20c92280cbb1087612ec24644db85ee136c0e9418d831a2eaa246c495183a123227fc609063913f62c888f687bf1824346433d97561bd423b42a38b6216cc14dc33d175d02b60ea858680d701ac05681c484c325b44b481cc84770f7c1ed8bbc84633c741ae8f1e844b27ac64089e68017098414d82250462047c6d5823b0016084a14dc2291ba909866eb8de6846708a46e9411f854609841228d75023e08cc6b042619b1209146b78d671b0e35f45fa8d7a848b047c6ae8261047f08ac6a1411f8456047c6a4422b853613f427f823f048a13ec11544ff8116344227ec4e71a4113ee27d8cdf0b6a338227dcbaf09f633842d98cde89f72eac670805919bd13e674a80071d2d13de76a80051dad13d677182fd1dc913ce7c784071f2113c67f28ac71fcd13be80884cf201d0a7681881fd2065092e81c8009207508ce08f8d4d0496139c1198d28823f0a74277808b023d13be2738d2489db0dd40e688d113cd13ae72682231c9d13a65d983a506ea2c5a273cd1b0c163472272c08100ed138e1b682af073906265d688cf1406163c47b418597662c7c5908981074901c65d5818500e20622270c42f0566118a26fcbad14062eb42cc88cd11ed137616682f90551136e44388fe89b318942c6858686d30da44a48bac89af17f434781510fad0dae5398c7514e90d8e1b5836303a113565d98b1719062c7a146cbb109720a32269cbaf05ba0744026836e89a3014c19b44cf96662eca266c6910292131e34e81d2898b2cbc51f8b20895712742518bbc85c30b840e8804101b9129e282820f03b90d865d6849d06c20ca20d2c20b034a04a40f0448b817a02fc0e24487975e101c1a0448592ae25840e942fd9762235417e8bae82931a440a4868c89070b74191447f841a074223ecfcd15523f3a23cc1db17b6077a23bc75d175511d65d88495183e123a238ca17144a2efa236c77d0f062efa05acbab175e105c26083cb066e061405a807103a10dd64c1837488d323340e64465930223344f4445f8fde1fa45df44458972111222bcbf903150cee19d8bae8893380470b44479c9a084472743198e1e0c62222c2d3068510f6379843c8887310c34b444195b210ca21fc84d0c061e841dd443d96a60bfc21bca9718ee2a6a21ac6d50d9910ce5d8848d18561242216c48d176107e67fc81f91ff510665018418885730241274427919227ba1f1cf6107c63d8a210cf3d1e99107e7cd81f51f39105680d8414883b227c0e944198c5223244f7838d990e0e3220bcbaf09820cea1e1c3c3204910561e1902288132a8c5508bbe880f28c420a8bae87e30fc434943f584a2301412643f198821a521f7c6230bb50eae5ad83aa87cb0f2c5d843d98732304c1cd43cb9756130418643c9975a23dc63d88f4878f27045df43c3a03e07ec81043c18dea2a4a1dfca0307190ef617f8b1687772d4c1d5c6f50fa1)) (q (ReplayFast.packedGroup 6 0x2ecc5a981848e071a4462586948e03076403d81dc8dff2eb415a83288dfb16c434845b9820a041c5de413d825204f409345b586da0b442eb45ad958e2b0c2b182ef1759016602c85b5175d0ef65d98b530779125e44082448727125c1c944f581121b44285849798460e52248c1ef03a50ffe1ff85ac85af0ffc16b42d98922125a149c63705250a9631b82a4854f18dc15342138c6e13d208fc491023d02ee24880ba8117124404582128597002c165429d853a0b620fcc29d03f10b5614e82d48b37166c2dc45b78b3616da15fc3ff057d0b161ff8f8105891bee2cd8fac8df3166c7d7431184e60c420b0c16102ca0712378c16d02de0712373c49318021582266c1170b461332371c1d30bbe227c54c46df8d72108c5de46dd92e225cc0e646d996a619be597866e82d72ec4260816b0859152e5d785b115aa152a36bce4d0442393a369cbad0696010419346d18112142c1c946cf97661e6c5aa85508d9b097c2be46cb96a61bd43ec46c98dc21b7c0f046c7947e177c53a46c58a8a27b2323c5cd0c8e0732361c16704e20952360c88b03a51a9e7e686a71f9d1afe13980b904a51af62478c2d0ac51aee19186b9868e0d245de46b7828e063235ac27104ad1ace2908f111de23bea358c77d1bf51abe2fe87d48d5b101c51383368c8f2cbc4418a6e801712446eb86ad0015166e7d38a451f5112466ce86e11b3d0a762488bb08117022c2cd829c8c6f18dc3238bac87ff3e141ff8f828d5b047c05d46ab8c76180c29846a98c7e16a42f94049809200dc2b246a7956e2ad40e9469f87ee10045de431b8bfa135c3e885ab063517ee0be857e8aeb15d42fd81d08d1f101c51183d68d1718fc2d480ac8ceb19d454d468980aa289c5d74687975a22242b681b714d91a164408a6e8d0718ec31f81cc82571a4c095868c8d031a6c2fe86968cff074c2d284cc8cfb1a6c2fe86928cf700dc023856487df180c1f742cf82ce09e41fa42a9859e0aa21ffca1307fe2eb233cc60907510dfe1bf8baa8cef2eac3b586eb0a5d01e604880788ceb06a454946738d4e1a945df4671975a0bdc0e988890ad919be51f8556822b04542b6435386a60742336c49b177918b6138862c8cd71dac0e9419f9bf6067c6fe46698dee1f62333ce4d0fe2393a331c53d1bd606e2115c6030fa1084e11582128cbb3c9432dcefb1e21195e6fd87791bf915d604283e107b10fb67b083ed1ec505c65d586eb153605c42ba46538fea074a099cbab067a1bd4099464f9c8219367128e2c8b0b09e4128415182a21fac1be8585177d192e72687f51c9d19260d681af0389191e758888f1d6504ce0998574822b30fc2b54111822204540e846438532073231ecf591ed501e603c85668c733dac7bd46379d620af4759463184f218b60b3824c8c57059c5d5462584f62ef2311c70f0e260732310ce2d1c8117662ec8bb08c3f2ec425d857a82b729bc0ad8a768b17162c056461d82f205643ec45ff8d3617fc34946198c322ec230dcbad0b322b0c2ae457b9762059c21641358b4615ec09a86908c33059c260842c8c2f1bd43048b5b0fa1183e40f860e8c2b22142c446138dda1f62308c60b01321a32307c7111025183626185628bf70ae41ee839c8bf32eac56a833c8bef09c412c45f58e321c5c0e645f38b2202b22f8c145024d17be0a581510d2517b638b84348bd727dc50084088bd3290452181cc8bcf22042b944db89b62eb22edca410bb5178e0c98199061d177e5528aa703a517765f0839a88af2eac22b830c8bb7220c2c445d9891e2ffc2b0453b885e14ea2ebc2af0551175616882a88ba70acc15445d181120e522e7c03d02d615922e6ca47149207320bec3ff140a2eb20bdc17b02fa2a4a2e5c4a11762109414645c989420bbc24945c79e863d5a2e2cf431ea5170e7908f348b833bdc786429f9dee3c4a149c293053d10f67298e66883f38a471e441b9c52390a195cddb1be906e66ed8dee806b003c00681d500a60cac01a407783ca02f403f81b900ed0b0607f80f50879097620d82c0845708ac12e41f983f2107a16cc2d9083d16fe7e48fd88b7b3f2c7eb45bb9f923f5a2dccfb11f7d16de7d88fbc8b5b3dfc162459d9eba3dc22cacf5f1edd14ce7ae8f6e8a2f3cf47a744fb9e323cb227ccf1b1e5913de78d8f2e89eb0a0c781427d9ce609f2279ce7504f913c67258e5e89df392472f44e79c963982165ce211c69002e0058e0e84bb35ac12e422b859608ac6a242cb9a823562125d02904950ac6813824a846740a48164229a04e40b205dc0bb1bed002e05d800b1bf1047e1148dde8177139c11982cb056202ec08f8da889cf08a46f2449784523782125d02b04950f0e80e83c2883f402c27742dba00e14ca0fccfe303f10b667f081f885ab3f7c16a42c59f1a0b1215fcf8b057d0b5e7c482d709e63e5216bc41f1f410a0e7618282854f3afc15342a59d760a9214fceb7053d09f6742827c852f3a0c14b42959d020a52149ce7d052509766c0825c81173344045429d999e022a125c2d704960a7481b424b849640fa16bc2db05ae0a7481a42d7849640f20fcc1f91fee13c47f641f983f2400216ac2d51fea13c47f542d583f23ffa162c2c509e63e62162c41f1f490afe15f84f31f2d0afe20f8fa285070afc16282831da50b1627b8ee0857f13d477742a7854e) (q (ReplayFast.packedGroup 6 0x1a0c2d483a10d1a121c16e821d0b1d20b63378bac8b1f04bc0ed456b975a163c4678a030ad520ae08b811b0bbd19be467866e9053059c2fb4617953231e454d4325909a185a013c02d004e0c92413c2bb09e912461f489c9092116061f080930b010d8e78e83631e3d209614a8e571cd51fa61b681c48ad31fa42b44637812e07421e6c3cd18460f3a14ac63705290a4e31b8292852f18dc14b44f38c6e13ca13ec63704f9208e0e8830f056a0e6a410c4cf0a9d124624881d08ea323243a88bb088e7051c239481d80b216a4131481b86ea079c39e481993d6321c4f74419944e106240bc4c10865193628e8f508a2b396c28a851f0c990416128842b0209205628581d88b4f133c59881d88aef2eac2d385768c5b1b0c5f5862c8f0337ec3c08dfc90273c744a98f1e901f12942508a6c894b12945628bac901b2a4c6448a949017288c40547dd909a1bd43ee42319e3a3c7c118835290171a0c0e688cf13dd202600281d2900f020c06e470f897211ca321c0f501fe1c3c36a86ef0c85201652484349007287c213420f841e08245de4801975e0d045eb829a89933c742428f1e880b2ebc2648057066d0fe620283f885331bcc14c47ff86e6154231bce79106639da05dc63701761ff46f940bb817638223fecdfb1bfa37ac6018de88ff73ccc1b98f308c87173432147f994da1fbe6448a6e8fdb133c59783988fcf2eb42ac8c3d0ad91f9642a884107e904ae304812a8fc72ecc51f85488fc327ec0be8745018e0e522c5c8cf0b151f7e5388c7314e91f6e0e8847f010e1f3e02d805f007602ca215c42b04a11f365d585b10df117de0d185f68f97215413887d68c4f189c40945c59ece3da428e8f510b891f0612f848b049d0f1e4dd83c6898f131c34b46f99756213419e46c1965e177c363872f0db61b020efc1df17c207820cec96b0df106560ca819d061d1efe4bb8a2313cd1ef6726821d1c9d0e761cd8be107391eee28481fc8f73101c511830f0b011ede1278bef04a91be6597854889e30f2c21944e789e2139c7268e4f1c8a303471c454186e6150218ccbab15aa0c622a4cbb30a9231bc2a746bb8d7615145d846bb96ee093a35ac1670d6916de78e8f1f0a42257c5d6459b975a12ac35d41518fe60542162c2c50b350a9616285b6852b0a5415246378176382a2cdc6f90b350a9e37c8fba85070a9c31b82831e091d5e1538f008e570a9c77f42bf9efa0afa1e5c4c317610dbe1b7872a816b0f2c05a436791360d9a3a4cbb303661a6a39ec547038a14ec3ab45d18a16174236cc4cf0e791aa626787488cdf1c4c35444cd8226133230ac66f1765174e36c8bb28b9f290430a45c98b922ec2214c2f50b9d0b4621482d10ba51e3e17c878e8b6b0bcc21c85b489b316a426c471f93021c7a26ec42f06da0acc26e41638876058a373c6e7176114de25f827b0a6d176e4b485da8b97172c5d846b18d6237f2195c2d906551ec62a687af8a8a2ec23d6c88313411eae5aa854c8f5310e421d81c48f4f0e9436c47a3965e2eca31ac5cd0aad183e31a883f0f36183a3cec88d17591e665d9896516a219ba3cacb51060d1e4e5d882e70942123a3c7c43905511e367bd82be82cb05943c4c0550ac91e1e33a81d28aef1dbc2bb40c584be0772061c0c3018a07121ffc3ff0b6d16ce1ab83691779016602c85b3175500ee01d803f03b90a4615e82908df73d9c16bc6fb1eee0b5a3c2cdfb08da37f20d0cdfb034237f23bfc065040d017e02f806303b9016e02d806103b919ae3b7866a8ef7008400c847f012a02ca31ccf590c720afa1b4cf1d06d23c7a1b3c5e910fa15ca1abcf1f1e3a0d5c1b38777975e14445d647739e3a308478f435b86ae0d6c5de436986d20d6c5d7477187663d42234c8cf08d11d2e5d581670e951db6513868c86ef1f5c62e87d48197032c0e841e38a1602240f1428b8516314c1bb460793e2314c4f3447f841611fa207c6b9081d0c7630387a106391dae4ba897903991d9e7268e4f0a361fdc5df476582de003417a803d0ea90c8601e83208cdb127c33645159cba145471c8e4085132ebc1778288849b09545f5824c8ec728fc3b0c5df15351d7e4bb8a230a811d760d184a68eb72ebc14d8c1506751d5e166836d0ba5175621c85d48eab071424585648b1b16bc389858d0159199e333864b03a5136638984d88133030c04c47218e42279a3a9cbad064a3044191475189422eb204cc0990acd0fe61fc8bbc8e9b1be47dc474b8982098a2dcc0890e89103e24e84ab0b720fe420784228e932cbc39e474798220e622f8c2b90e7d058e0b185f08e8b05f44fd83988e871b8453643d387a630541e842bd857a223c5d6473f873a2f741cb473d87fa02241cc473b82fa27a239cc28105a61cc654e8c5f152d0f2e5d78bab009e130419d803907951cbe5978a3f0e511cae19d833f09860a04549472994e2316453b4483975a0bbc2414727825a0762392c8a70ae51c8646984ec8e3f291c2f3471d9756062c5ea818c8bcf23342f3471b975a01041fe87068e2f0d645de471580820c8a342c1cd0b9a1a12388c17d13f60e52386c1cd05fe229c4668572820b21543ec4007820a001a385c08707311c267838baf1e4a3c9c2888ef30b811a6e5a985508bbb2b142b144e386da0abc2ee84e2898f1a6c2634707975a0aec25083208e0b) (ReplayFast.packedGroup 6 0x45608a8bac9173087c10d81d0840f11fc10348b79bae198a211c10708450b567ed82d4916b257c5df48b38db62a9c53948b1975a11a430d47cf8162030414d417981061f3a0acc15902f21f4a457c3b907660cda456c0590eb521b65508aa310d922ae02c80570d19229e4fd846913dd228e05880c1090d198e19588730cc620ba0ccc20b033111e6027834b0eb5066609784788327064c0cc81d091432ecc51f8542913b395c14b422d8fe22024116480d8e56203244dc21502bd226635180dc912f18243eb44c389862ec244acf290785224e2888ef28f3b1e742ae4891911a2402099ca3f026518763e8861d0fb104ce5a98bab0dea0eec36581330c3b052c30e488f846207ac2644675975e3c2429083ea8c3b2a6c33a861d03a5221e32487c08edb16c43b6424b8b9a1522001c6670006211a117c22f04951be64ff884a824b048c09286f8857f3d9c15f488595722a8453b452f950a14ba2f4c7571e2910f621e84c88bcf17a42f381cc90fb12142af46fd8c8a1bf2425c62910951bf651389ee85631bd433a422984520ac233fc6f50df9045e33f81168373022c0dc480d9e2a1d9679488368dfb2d6c454880c8dd73d6c7b543a18742085435c46439c9a393c27586fc8217042c3cf864286cf03e4084836689e700440078764850713cc141427d84fa0a0a109c4f3042508ce13e8212845f08bc1194229845e08a21e1c6eb078520f63758f4a906f1bac7a440bb817620f214bce71052d20be70388368f2f20bc5d7440f8946103a048c0911759161e2c38bb2833b06745d945ed8f2e290c37985ec85a30db416841318dc204c219ec5af067921ee04380b290bb1b840ec462f8c5e18cc0e6441b975e0b740e882c3067d084610881dc83b7076c20d46058c0a0fc2421cf271085197632e885c887b07bc1184293887a0a4a371c4cd03a5045e08e811702361b8a43cc2a71f8910f620f843c90273bcc5d68baf1e12148421044159e3a3c7c40984148ee722942a5470990861dcc38443eb9e2221ba1f3cf611ec60f9c1f58bbc90ef39bc14b48759f9a2aa47e748739c0a20da37fc3450dfd21c604a820690df3c94421486d850e177a14ace57052921ae01f806307a521a64fd857e862302e41884867868a0baa14acf111cd60a5477d486583b638ba20fc1db083d218e78e8f1f0b6e256c5df44919ec23d8c1f6849090c33bf47884491939a124242fcf2510bb210c7a2478782661e1a42dc847000a199a42ccf550df5215e73582948f0f05c43c344299f9a2aa47e7405180a202dc21440ad8b5602b22d0c03d0ac9162e2d0858a90a3148477844218b82108218ccbab0b620c62427c12d024d096e136825b04a919fe630867e9097289c4f7465d9e122ebc5d68ef30a421972424c1a30d850fa61f681d11ec20fa47b1467f822e046c3fd45e58cfa19fa1f7c5e507dd14a629484c4908f39341168e4e8ff7177c54e8437113e1bb40e945c38dda10da21ac1eb03a501163798434806f00dc0224415929e074a16dc2db0829145e3148449944627ba210c7fb0b850f0e3fd8516847f1fec210408b847e022a0edc1db08910b2e0ed82ca8017076c0058e211c6d08be11783c2882b08bc20a48438ff63cda41ec1db1c3920de0ed8e1a8dd71fec79c444388861a4a022c0450ac9185e3758aa70c2d20d62678089072520ae04485a68dfb08645de43cf880e288c1e742ab975a074416e82ab064d178e09688148b930dcc4b5839a8b0f153464587fe89e3289c37e42a188220a82190c09703c10b7e78387731e1108be80b8b5d203106562f18195047508b6110821d03a1076e70881b31c2506ae23f852a830f1d347e2415791a2234c0e64027804e2eca048c3fd0641023e187839681032a9453b4027830e009c04086e1154a2b0c53c4081830e02443c5882d0356022412f8814804f061c4168bad004e12845d84027845e20ac0c3822d0f16061c04881ab02ae009c10585c90a16076c0408bad17620bbc41a8b7917620e940ea808e845b2ebc16f85890749023e26e8586804f142c0ab878b012220d43d08b79175a2ec417781ab000a009c3ed81d1106e021c5d881ab098613c42b0816f045a14ec04783710acd20de37a8674906b046c08b889b0bbe1cc204dc43d0525009e5d682bb05de009c1a5883515aa163404d48358dea19d4261875a82af08bc2a7409b8cea055c0e6407781360dc403b422f8f1608ba419c6331406233c4f5482f85de1ae45de84b1068115ae15d8328845f15ac0488187105a1e7c5d8882b09420dd416f82ef045e1bd433a458d8c66234c2c645878a761bc4247422f83aa142c1b981ab09861b9c29d80810b0e11440ec822f045a13c216fcbaf15aa227c46985af05bd20b655287288ad7260441581870ad60e921ebc3d517d20f5a415c1a7036e1cc2413c3fd104d172608d81170dc204bc2ef8a708b1f12942b141b591920bf430c8bae830f061c0da873087971cac78a40918dea19d456a83cb10561cc40488bb287430b7410b86b88123061c44d82810f3e1e2c1d281b303aa2ec45d786f501220e845d7858f175e2ec4600822f0e5207545d8850b0b9214ec040845103b1163e5d882ef0e5210cc250850b09ba08b437386f1010211440ec43a18cde2eb2048c82d05de1ca4250850b0dce14ec272808106e2159c3058091109a)))) (q (q (ReplayFast.packedGroup 6 0x213437784fe826b05c409a81d28c7718ec301876c87bf288c1ef43ef8f420fba36ac6d50e5222040e64427944e109a4b3cb2f1109126617781670931151617f8bb28a5f29ec29744a78112129a235c2290a8a08ba233c46708d525967848baf09ee13ec428872a88d711ac19b496186a21a3a4afc375077901f6324807c8adf168c2b7489796aa225a403c101100d0f561b983e107a919865d782cd0cc10e361c6884a8cc30be419b458f975637a429e89548a63145443b44b78cc214c2257c4af096e2ef223cc2ef08f10e1e1c3838503b113e62c78bb089ef13dc27c82df1e29257602b84c1066d256615688ee8f9b2b543e649579762130447d48ef8046007447747738ee62eba4aacdf310e50f4605883d0904308ec39f45678112077441041998a160662048cbad05ea024203fc07f0acd219e011801d10cd254e1358275177925460d9879b04a9253e1fe8834929b391472d45d182fa17421f5cbaf1e0e14441f543df909a0f7a41acb2f1069161e1b985868c4f17d431346a5976628fc35242658f020992456c04f03211c5638a847e90db1e6c2aa47bb899e02241ca46a596ee1a6c2f686270e320dd21fdc3fb0f7507060e086a510d9219e18782b510cd200e2088bbc829307ac0a482dd11591d0e3708743191629ca040ca3f11120a1404086e10b4d175e16685d68ed7233c34547339406200a367c6e10e65185e30b8baa81670734234876a810f2ecc5bb86ce80bb017c043805d016524ee1a2893a929724fc0f08073012e063a4a4cbaf1e1208c427d46a18d42286c3494945898216b2226c44d08a207624a1c30f0e8d118e0978462827f065409f44998942130424c493f80ea01b40c7438391920e0a309c7f10c2524f645c893d1172085425f493d897e085c0e8413782921a4409b81d2902f0bbc40b493b856a0c9a196c4a1065924e6341846913d50b260108023175e0bbc16e82c90972200249bc7d902961f4249ac5910f391fbe56387ee85c72eac2d1876f05c524ce5d885470c3123ee5d88547085910d605f803d11f5063e5d5818d17b2063a132c657086a065a0fec26503f90f461ee83d09263215441f82508ed71dac392408f8e02023a372c6e505ed12fe25984bf177910165d7841305a61012363c6c703a51c4e0d985508c03097c3248256878f18041e389b08c6302e43188713175524b616b892b87c63d9a43dc82b0a9d025604a887a924f0dfc261849286231afc6008310912328342cc8ac3112105ae5d882fb02d510ee5d8843b08591ade5d584bb0d6d05561ba8bb2829b05540a687d287e318a451183f0920b02ec6eb811e89532eb456284a881b30bbc06c42c385862eba09fc13f175517ce23485f291f7004447d429981ea0a62478c96b11e11c96520872491ab23545d748df85de237a23cc479175d024e04280928feb260c482422d8fea08b2492c01d0032065a491c023003e065a490c2b507ba0e72016c341005a0cda47acbb316a613a2418c4a10dcd1d4647a8bb28c6f06341318636867f2ebc19f8bd90681156e418855a8bb30bf43a885d8923f02241ca83990e02031c0bc46c78db61b1a3c8c7911662155248ec5050d71246e15d85d08e170abc1ca43f38a0a0fcc3854457855e1e3a09fc457031a013c09f4263831a00ac1314225944e089248cc08707c20e6204cc07f01311eae364850b04891b3e4bb87ab19161b3a48bc5cd176524561b9896b0739244e1fe8041104505860e2816100aa06422b5cbad094215aa172c6d505c924461b682af0735243e2678554921b2ebc203848717b20cfa484c227091d241e07c80f301ea202a392c8810e4924163d086aa92072ecc3c58b53060d147628e8f4084cf1b5c0cb421984ce08640ee433b85f62eba161c8010676013402981d10586071247fc8a9175d239e15e82b3055e239c53748fd92d60ae4478468f869e083a2c4c3dd058e1a3a031c2ff039a0dd42c4405d80ba018a386c9770e19069e0d381b7152d23ee0b087888e8f1d1c1cb406380c61d1c45f45159c5a391c28a467f95aa19fa45fc06300ba0e5a2f9c1cd0d0617ca049c3e10126040405945038a0622fa2d2c5df10da169434848f98966158a47bca450aad0ce657a8af11539067e5d78339183e0cfa0cbcdfb1bfa14f45d5819f032d1a6e5d9879b0d351c7603680750e3923d63cd855091e70dcc2bf48f186e60f7439f48ef861e1cfa476c669031523ae0d986cc8d7f097c0d186be8f3b2eb4561879c88db286423648b592b622d21aec643069e13aa1a9c35d06a50a6617f829891d304bc10e81d6816f02dc2b248e795862eb246bc88b1059189e420879b0c4d228646b88a091cb18442c148d5868a2352471c23f0a65237e24e83490a191fce3f981d291bb1b545218a6e91b711a44f443a1868a0d2c1d0413f827e074238bc47f06aa083a275ce4d1c9e13ac423821906aa1c5a46cc6570f02074a1b5c6db154e0daa46bcb77176518961368624874322e41d048d5858e0d02465c9631446229a463c76f0e6d036635c84ab0651035e06c80d682f311fc0bc81d081af035c0eb424b97662cbc1254627903e189a462cac30daa29241bd47ab97661e6c3d54197832e0742461c04f067513f65d688cf09f923065de820f04ce0772046c08d03ad22fe45c81d68fdf1fbc40748bd8c1222aa45dc4a50925) (q (ReplayFast.packedGroup 6 0x16de5d98a3f11e906fe78e8f1f0b6e06fc22f87f3177d137e5d68ac31102137a481cc8b0a9921c6169802c8fef257c5d947f1804e0c1a2e3cbb31662240a28ec6fb0a3a171a3b4c6f515aa1da23b7c6eb0f19171e2e3892c8dd70f8c37546538fe2194a2e1caa70b8517fe51185fe8c2f130c2608616825b04b40d681268ccf13244a141f783d207dc0ef41478a4e068c1388147041a21c21dcc3b9067d18ce02a8648886b1ebc21a81671761146e5d884c102ce26da13bce4d1c9e146c33387f704ed15e60d983248adf1a743b7856e892312443c6451980b215e21dec0f501e618cc28c40ff81fe1e7c1de49b78a8e10ca30ecbab109a1bd41bf85a30c3926d6272873c82e31e7c0b849b38eca1614089897f105f211c4124297913a20bc14b43eb87d63d124d7cbab15aa26b637a837e8cef2eac56a8676935705b421d46558fea180c32a86988d3728fc34d49a988323bca4d3c47d0b3922963d083a505ff229417f83c195aa0f024d2cbab0dea2b542d8884d06fd25c617f861c91f30ae427a467583c611aa1f5c67507d5132e5d8849d11f104ae511812a8543132c15045a595462a8441885a4854309ec150496184761a7c1cd433181720cc241dc48b00910a1e14381d2906317f44b847ef9076214c5df4491892218f23f5cdd701151d360f1822889df3ed427745bd9e0e2ebc27d88930e550a9e15385bc8b3b1d342de44ef8e9a3f1a273cf590b390cae19584ee85970b2c27742db8656139a005c00b09cd0a76801829c83f3400c0fc41e3a0060b6a0dec9e7037a27a202ecb771765016e00d81e2807700ec02d805c838712843f7418d92c206320dfc1c3037e256c3f5845f090907f629c81fc80930bec02445698db615a235ec6bd1761175e4188bb085db0bb42eb42f1801a0bc214cc0ff05311836113860c925724ac4ba49a380f207124d0c23f0b290fae5d68ef107d52676522842c93372b1c24945d987fa208a048cbad05760242283c4a5092907f624f8507080207f224cc1b50bb22eb424c8bae901b14145de438382fa0e0a288cef1175a2ebc783851110191bb64ce809a87d73bec1f5440d881a108a149ce39052515a637685689013195c3c08808933319ec4a149759e0e2ebc2f48974931b1a8c38146759dfa3c4433a411d9c9e1fc4726411380460084118410d821a044c1b1411b823604741b1497f8032006c11849758eca224c43248099012065a4b8c6730d2524ee5bb837513d11d6602c86f70eb2062a497c5c11e8921be437875688df11bc7e0492b8bd21612432cefb1255076e43281da925726344cd48378a4220323d6c40700b224bc4cc4791976628fc3c8478b88161b7a359c971165e1eb2327ce390f16193a2c2c7650d6620da223c44710490b5e2c282d689a32ebc25c84d08fd325fc71285148eef3bec4ba447780b211da3afca6314ce15b22e2c6290ebd0a7e77e829e87832d4c1e045858b8a24aa264c3710fd1027649d8bac811b0274046447381721612129c2571802094a20ac4bb08e50d8e2648415175a14845d7423184620d8c3bb433781f60cda4cfc53d0372107a4cec265083d266e3b2883705be3c421a2c2f103890ade5d68345056d2666163819e809305bc02448198c52280c40c49979406145a4c9c877079520c621284b905de20c21a3cbaf068e263e2058340926b23540e848739bd606e209fc13f175520be223877480e32eac02b827900e114366eb808a827f0f841ee813e88bb143422e846103b110165d78547080911de02b84768e2f24d45d6468f857a13f2268c2d3082605020c6c18d06b211fa186c87712c90636347871682832ebc2a384d10389012e0ca818d061a0504025830e8eeb38e420f4569954e1dd42b4452d975a1664501852c8117022c439882f0ffa06e241ec2d90b1d14c61658530826b04d45d5414982922eba41bcf2b106d1d5e795883c87873cac1e144f78eae13da4c6c7571e2d1cae39584f692eb1cac78b42979cb20a5a42bce5910ad24167228e5c902f2414718400b920a002a05dc0bb1c610cae05d800a8117022c19540d981b22eb236ac6d50fbd183e5bb860e87ab25dc1ea47918f222eca3ddcb2f0f751bfe37f8bac886b205c5d842f185e210d204cc37101310a663cf829892e7016442a80fb0d210fbe4b983ee81ef215430580f70d2d219e16388668e27291438948df91be2eb2392c8cd12ea1c92481ca3f120514c627385309313321c1c149878a761e4a298c53104f922de04588b685b3022c16c484b87fa0ad41c9426193fe09840ab884a8cc7198c352497f9c72147c4a640858202021406e42b7856e1432331cdd7023e02ec7318233130e25fc331808b1ace0c445d84987801638cc27345d786da175a4c2c9051c4a002c71884e692ff38e400584ef09ce147c7128e3092fb1b843fc457797562b542bb495d92ba2eba09dc13b029e1f5a4bdc3dd0be125e60eb821d0fb115665d685590a5a0af438845c58b8e1712041c0210032097c23f8083034614aa3e6c7cd175507060e0840892df022c6eb866283c704bc23f81e292573d042e3892a8e1302e4167432389560c8a33ac6750e1221ba04ac20d07c202524b6c089102925a65d783510681210e5bb8b7910922ec220ec41d153d1706437884305be170248dc9250f02216a377c3fd123513fe1fe870a82e3) (ReplayFast.packedGroup 6 0x7ac46487810cae152a07fcbb316a6171c285808904be1fcc0d9879f0f42205423484610bf60e4a065c0cb176628fc5a985c7104e097c044851f0a162494491830f1bfa0dcc4c088fd0b721cfc0cb82bd05661184245896d112a06cc0ea85b71586099402286f30e46069c2af40cb976628fc5a9825f0fe61f8c3a480ff0f4220ac234846101951b8e1b988fd0e7e065c22c889505f61b9a213c989084d0cae1fe825f02ce1b34128832b0c91117e374845f0fa50dae712836a8c0b288c30246999446168c30486988bff17fc37147a5801a0054443479190de3f0423e86748ea31914408824e8637130c246413b944e0c6c09d87f48d4b2154420824c8c5b2154422824c8c2f1a9431645ad8086157a1b5c85f02361992078c36b0c2e16b2074c09f01d203c45de471997662d4c3a846dd8dba2eca367ce630f2202245618bb3147e1e940f381ad0f361fdc29b87190b22097c0ec881f0d9d1e965d989830f4a1542436c66f01650afe7e082be8fff19143208252853f21e414f476f9ea2240c1f188e3125d10ee25c843a89db145427646dd96a621b231acbb3165e1b7431a413782ae04da393c16708ae1ea409e834480e701cc03681de864301d419043bf8b8e3d444718e630f7a38946b382d90176253443b886512063dcc3c682c50b3a0a7411481e305aa13bc42c885f0cb60efc784460f8366133c18345f58b9a260c3f942418482183c5d545438f521dba275c07300da075a123c06d048d135604487010c921ffc26a84fe848f171c039853703ad09063cd8b530b8e02245bb825f0a6e1c041208bb105f60be432442418f36171c0448b7704be2d4c29b8701048e1e6c4208b7704be13ac04b870116a609043a48239035e06b43ff85431302260c2fa889b05321bcc393489b91ea07540e284ff175a17cc337805907c91c9e3708978848f2ec42608167048e267229bca3f121d13ae10581a303b9025e03a809686bb2eb477985210cc613ea150c6490e4e0712077c2a101de14da19fc35d06a213aa04cc0b9013108160458bab1bd214f410240cb8afe21a420184f4805b0cfc01680ca900f02e44034267817614544a6826712a9064e011801f0326226a056c1cd0d0602b244cc85f10b1225632489a2812f025c0eb4107820e0fdc06e486184be232443488510d750e0e1fe838317592146464896b13f61bf241fc3e31762398c35a88771c721cac310891a8ee71ebc5bb87088bc7068c35a451f835a178a195c4f3007a22644b942979c4a0b6405d883d0a2a37a45d58dd70a7a06e414b42db86560b6c28f8e25017519ce42a883f04a509a604482690a120772139c85504e61b2a338c963114d170643085c085bf24ac16f87648b8321bc42885c08a3b37a447d8baa845f147442c422984521ebc117400784de001a332c861096a214442f454b958619c2143c673050d026604c8894871b19941c64137975e289c5d585b10ee6152c44f8683026d261e5d880bd017e261a33bc0430d1504de5d783090cee04da4b0c05309e523ee6eb899e89a711f416a42c98592134a0c3c187021a257a102c1b903b5080e102820307a50afe1f18fb308520afa463c10b0c4617ca44ac6f1049d1dbe4638bb0853f0a7c25a88950edd231e25c88fa9003165c463449189720b4c400422b909a08aa0c3c3c31ea2257c0c3897f09211dbe3b78186869f0d3c211495f9ea221bc273818712061e3242ccf5107c62162497c78d030f2ec41ff8186844b191411244498c8a1122196c32d176124b604488210a0a258248dc825057f3d445d888e310ca0afa449c34701b121e614f85c090d325ac434433585fa279a199c33506660f5a3d3c84d0d951bee5d78bb308322eb2376c765079610647844675912a0ffc42f876f030d10ae23e818683f31bc42154187830e16740fc463d87c63d4443789030f1a0b1442f86748bb73f042eb8fb28b27217c08dc1130236164c376446b9766176c3d342bf87fe11aa11fc23f1eaa18f41ff86fb057e1d36277874c90af20942f4446b8b76240c14e878d10ae11aa33acf550df6246c3d785be854f0a9c0fcc2d503f219d23a6c47d0e9916fe43c85bf053a224c117474d854e1d3248dc8790b7e0a74114889383c611f416a4857888e078a3a6c29d05aa1d323bac8251236076a3abca3f1765111e0c382d48017205c00541db83b6111c3ba88568b27044c4bf88468a673d441f187570a4214ca2b7c5930add1d5e7838baf0eae14cc449865a8df33c1c5d78861125919361c88f40896b0a7c49743c38df219341e143eb9e0e0faa1a4cbaf096a0d241a0492d90de224c2e0489587c61be214bc1db052d06fe086811b037d03fe5d980f501fd0bfe07c810905fd07e67e981f885ab3f4c16a429d9fb60a72273c89509cd0f0e1e184e6847f08fc2734533912a14ca3abc3c30a65165644a85948df30f0c2ca45c18b821d5a32ac5c11e8d146642a81830a31016e011805a8c2f12e430b461f93562ec2276c8770a6216f201acbb109ca16d401a428b82ae0a2a222c4390c3d030e0ab86f8806b0bbc25c84130de226ac2b180c3038a014c01a830b08890a3e2d88a270c522134085858d06ea13b432a828e8bbf24ac43289a91e11012e0258baa883b177c20e4795976628fc3ca49039ea20f8c31e47618b461d823f9cbb31206154234dc69b1765))) (q (ReplayFast.packedGroup 6 0x2ef44968505043e0af40eb81150b8e043c065825f0b6e022405a840107ee06846fe8dfb033614fc5de8505032e087c0628061175a2ecc13281d70dc2090c0d781b316a624b40f588c9119e069c5d782bd175a022412f84dd0542113c0b241a7958617d41424115822a06dc0d38ac30e8507ee0fd82fd1192233c46681b5175e29142608563086612a4256825d17662d4c1d2890f0e7e029c14841fb821e032c13285b7016a01845d684031bfa17ec0d38ac311121574396856d036e1a1c5398afb1765043e05a8061175a100c4798bb3119e23341d28b530b0d032e0658021101216dc05a83f7080201845d681671bf637f43c187790336068408782fd1192233c4668baf09820b3c5d784c1000a171c044825f0a7e2ecc5de892d03f61d7415687cf114601640ba80550bfa0e945a986490bea135c3ff855510a61a545948286859f06d45228bb3059e0e945a989e30fe50b3e5d98baf05fa17f41d28b5309d21fcc48781e713b62564478848b0f9e1f94455410f80c237f46fd85b7016a1004201819b0342043c49682bd0c35043e13d816704be14fc5d98951021d0966322864104a1043e0308bad016a17ec5d98ac316a6260c4c084031bfa1d5c29b855511e22ca459282bd08da157449c87230de62012065c5b7016a10040308bad0806097c0b38dfd1bf6066c0d082790172032c5d9810f05fa23245d782c70909043e2fd810f130626045d6850511e20af456184fd0aba0e941ba85cd0e460112087c69f0a7e096416786490c8217b40ea893a81972ecc05c836d055a256449684cf0a7e0b3c51f86dc816b24942db8923061e02245d980b503662d4c2e240b581963f042e385b701122494491830f176601847788f411c4a205c005810f00c23bc42e38e25001624943c081a11bfa37ec0cd853d0b6e248c1878bad0a9613241b6848b016a216c40b8e39129a084c06583731f823d040b3869b1cc60cc443b8d670e561434310882510ca16fa087c39907360f6426782bd1f6616e42148a3f04ca044c08781670dba0cc2087cd670a1a145410987e30dba25dc23840b58b8e022412f816704e2129c35a85f70a7214fc5de80b5021e1dea05ac6410a82101c5138689067602d2065c5b701122494491830f17662d4c06581b30b89032e2db8089124a248c1878bb316a6152c0308bad04be37ec6fe87830d622b0c51f854f0196020413285c50f3e1e8423485c906e61324479854903aa28044fb8b250bce11b43c287ef1522154a2e4cbb3147e2eb45618b5307361fb415e82ad0fc61c14394848b09fa29fc12989cf0bd621542a945c5976614dc2c3839888e32ecc7788bad1cc621dc3768f7308e116fe7b98bb300c22eb42db8f410852032c7d985c50edd153e5d9879b0dba161c3f6454b8b8e06b42a78fc102c61b845d9825f0112147c51f854b06e601845d68ac303ce2d4c3f18b1716522c9441a87a1057a11a4539846d150e279c31f85e68a9f171c2db8bb304be022428f8a3f0a963dcc1b98061175a06b4561808111b2192c2148fb303ce3bc47a081671c4a205c0058b530fc61c6458b86cf16522c9441a83310f4208cc15e8d6708d211b428689e70a2a191431f870d107d152e49285c704be16dc0448061175a06b428f8ac317660204132811311b2192c2148923061e3d040b38e25102e002c1cd87ed057a153c2e3825f0112147c7d98ef1175a050c0a28b531c723f047b987e3129a1b3c4bb821310ee152a2a7c381148a2eb456181890e09152e37684718e561dba1c0c97d024d018649285b712460c3c04483fd104e2ecc1c0802104ca152c1c08061175e16dc044892512460c3c1fe891104be37ec6fe87830d62153c1b98bb303ce2d4c3f987a102ae289c390863f0b9a11c22a7c0ff0916014401e84f30c52037402c86891319152e354839b057a16e21c0c5b7011224944918bb307fa065c41182b506e620d45d98a3f0a9101862db8089124a248c1878bb307fa244412f82f10c9216fc2a784c90a960bbc260892512460c3c2e38dfd1bf6066c0d08381056a07740ec81971172018403386190dce14e429f878b0955152e41a8bb3147e152a2a7c5b70b7e2ecc51f854e8b7f2494491830f01120ff45d9882706e617243548921057a09942dcca3f10590cb60b385bf054e3f0427784bb065a3eca2dbcbb3165e25ac3f1454d96a61532236cdfd1bf628a4236433184be0cc22a6c3a50a99102e20588028aa3154438c88ea88e32ecc2a58b29164a11c4303454b8a962eca2a7c92512460c3c5d986d90a972d4c2a74485975e104c4ae41a7890a2ebc5d980890a16069c1c9817d0c52109a242c5c704be022428f850b124a248c18781a70e7e0dc429e8bab01961ebc28d41a7924a171c04489231766209c12f851f0a1637f46fd82bd05660ae4245819703d603fc0068b530a7a2eac0d0819b034e195c15c819703d60af441388c905ee280c08a41a7975e059417d84c11856113c03481d7034e22e41b985750d3e14fc28d41a7889e1c4c4b6416582de195c29e8bab175e130417d80550eb612140b288bb18fa1f9a0b2cbaf02de14f432b8bab098201540b288bb0eb6010c43e40ff8916132444a40cb904e142c4928923061e2ecc06580ff06e623f40d38bb1084a12e42e3825f0112147c26e848b0a162494491830f0dc5069e2dc8197175e) (q (ReplayFast.packedGroup 6 0x189437b8223020904ee0448baf061e07441cb89590c661f3a016c407005904b67d98fc10855049e0878ef1003a0b642e38e25175a19bc6f5826710ee1434310801905b608cc4a488cf15862ebc027811b119e2b0c7788f73175e20640c4852d1406156c2038a29111209dc0cf882505a60afa08dc01906a614b2087cbaf098211e2077cbad05de1b4a019c4c102ce022412f85c7034609c401981f303e207b40ec83d30a120c3c0ca88ac81572d4c5d88baf12d60dcc5228b110a6e02960ea84c102ce022412f85c703b206b40d786490a8e13fc287899b057a0622050c5c70112097c0f081d703662d4c29b40338a4a03ba017c02f00660372043c85510821802031cb53074a1552030c0610a7a2eaa030c0631de22eb42e38e25102e002c12f80610f5e248c4928dfd1bf61de43c0808701423dcc0558e63014a08cc0d986cd017202fc05e86451ace143428a88770e562ecc42188511762193c5d78f090a761ea442d87a10f3e209444783cb1f663f04465865b085221bc0c340ab81422282052cbb30142021c5228b53165e0c1a050cbb300c62ec4030825f014a059c5d68b770d7606ec0d680a10a8e10645d740a1815601843d78bb104be02944148b5302ce021c5228b7711d60c1c3c081b700c637ec1fa817702ea2dc45b587e51bfa1de43c186b1175a17742b28043164a2efc23689f70142222444081d3106224dc379868281432eb42af83c9014102ae03087af1762097c0528b5302ce1aec0438a4516ee23ac18384cf0112248c4928649015e029c1878396814b018c77887fd0b8e38940058817176206dc6b3850d0a2a084c6eb81b91ee63d040438781175a097c0308925017e02f4322853b0f523ecc7e08bb308522ddc64388431cc638e443b885b0c421cac412877710ca0a7c3b7811b0cea196c3998f08810f2ec45d9806116ee01843d78167010e003c5d9806303762eb44998419175d028645a875a810f2ecc0508167035a37ec03087af049a05cc09386e100c62eb40da808700c21ebc12f88491c72171c71287fd0e12359c28686211cc6375c0dc8775102e24943c0885b129a21dc0318ef10eee37f46fd8779035a2eb404480a51e820b7c5b88167049e3ecc005823309ee1ac40558a3f021d02ae0308c870c8a3dcc6fe8dfb0ef2018c7788bad0f5e248c4928449084e3d4437d89031e120fa4471888f054a1e3432d88990e99029664381e7175a2b0c4fd8b2f06f6020438b86851612074c2f086aa814301843d7816703762ecc4998baf00c610645d6408780c21ebc12f8167037637ec0438887014205dc09d8167010e01843d7888700c21ebc5d98b530366059c04380a104f637ec0bb81bb1bfa1e0c3c08779033606840318bad0a3612542168baf094a127c17e80a501562dac5b88a27125a27ec09684da8277093c24c8bb300c62eb403087af190e146c2168baf014a02ac43085d10df904b60a885fd0f95028603087af04be059c0dd8063175a09445d982590a362ebc428842702fa0acc27a408780c21ebc6fd81ad025a05cc126406380c62ec404387fd0b8e389440b825f00c21ebc4928dfd1bf610a45d98b7716d62dc4731813b035a1d4412687b70f0214f432b87830efa022428f8f7310aa02846b38bab1f6614340d08849147e14040bb827b0a2a14c46eb8e391f82123443b81b916a61884033877503b207842d384f701d614241168bbd03ea2efc20487290ae206c44c8826503a63d041af85fd02a61dbc34b86930f5a25d209dcbb300c21ebc12f8bb116ee021c0dd82e703f62d4c6fd8dfd0f061e0409d8887036e28fc0cd81a10d62321c5b88b6b124624941678645130e0c140d98af712a21a940ba817704f612342b184f9015e02a405384a30d5a24b436085ef029220c429a85a50ae10c162ab8615099e022433342cf976628fc1fa88eb02ee155c30a848d099e0224057894283f714f45d541bb80c21ebc00987a4810f2ec40b3808680c7018c5d840878a7a2eaa031c53d1756018c5d98b53035e06b417381b302ce018451181fb16ee2dac5b88a3f0c12155c09d82cf0a7a2eac6fd8dfd0efa1e0c26184bb010e0ce41e389b103762362167c0630c9214f45d58bb316a606cc0fd81af035a0b9c03087af147e155c2bd80a7129d04ee03087af1bf602fc2d0817507e9021e26088fe80c714f45d581671bfa37ec0cd877d0f061e0412f80610f5e248c51181b703f61d4430486a50d1a016427982cf017a021c126827b02ee2ecc5b58b7116a6123429d87a9060a16ac2d288a902760b041e389b10f42018c0d888d882772ecc3d78bb116ee097c4248b530ee6289c6438167147e0c1c044894f055e173c19580bf0916192428086a5105604ec033831b0ff50c165d782ef128a158c3ad8149115e128c16e83050d721b041f942cf80c214f45d5816704be1aec5d942a18d762eca0fdc061190e2eca0dbc061034f1dcc5d9406180c214f45d540c78fda031c3dd41978dea21342fe87d282cb05945d941858b9a06120b2c1b316a61fca076c50503ba03b41cc4115977a0fe41af840c821f27dc50085eb0f0a1f7c065cb25176501860308bb0816b25dc5d940618b6e059c0d08923124a0c3c0308bad016a100408780cb03f6043c0658265032e16dc05a83f7080201845d684030b8e022412f8dfd1bf6066c0d0853f1766) (ReplayFast.packedGroup 6 0x78c11443398b8e2612196c5c71c4a205a01cc039176500b60168bb2819b03345d9432b8a9a2eca056c0ad17650c7651f8bb286372d4c5d94319947e2eca182c6ed17650bfe20c8bb2851f0a3c5d9428b85162eca172c89717650b5617f8bb2859f0f045d942c188322eca15fc96717650a9e1f78bb2853f1d0c5d94299929e2eca133c951176509963138bb2810302045d9425985ca2eca128c2991765091e4788bb284871c345d94241918a2eca11cc82b176508de3f68bb2846b10645d9410b82162eca10ec7bf1765086e3608bb2842f1cbc5d942138e3e2eca0fdc31d176507e63238bb283771b2c5d941b786f62eca0d8c2c11765068621f8bb2833711945d9418f87762eca0c4c3a5176505e64c08bb282ef291c5d9417593062eca0b9cb09176505c657b8bb282d31e7c5d9416196222eca0a9c7a1176505464b58bb2829328fc5d9413b96522eca09bcb71176504b65b58bb2824f217c32d87cd1e1104762fe85ef0fad04165d586f516a616342bb8ad5114a25c2070c97702e2202a06fc2dd0eb50336561837a815b042c34183de81572ebc18c8136814b094c126816d0915028625183fa80ff097c0fc40758cb60daa039cbaf097221c2036c6a301b901ae00c801f004205e2031c07500da062a028c1af035a02240b3825f07fa0b9c3858649091601442d0803d00b21a2431480dd0d461c0a01fc1a30a7e185a01cc96b005a0dcc6438981130600e405e806b1192055c4698bad03ce292401f84cf00c501ae01c80bd017e01cc0f381c501ea321c035802d0c8a0e0c4c1825f16a6061441588350486029c4ab4073805a00e405c8a27190e19144f583750b56197c381406b82ce2ec201cc9831302321c12f802d06e600e40068015035e01fc4158a2716a6061407a88d30c7e16ac3088087071a05a4056403993062604643802d00722c4457e879f02ae0dd436e825f17621e7c0b381b304a60cc442a8a270d0616ac4f5865f0d2100fe04484ff068900e664385c70112097c01c81ad03b22d4c29b4039990e25ac044837316a600e41fe83450a6e1c2a01cc02d08322eb2016cc8712ee00b2019c38b0da500b65d7896b06e602245a98033035a06bc01f8baf006606b45d881af005a2d4c4b5825f011206cc12381a30482398c3de8023003e13040b3898313023dcc2e38f4100d6133c57d81d7012e023410e8fcd00723ecc03981d500aa0dd4085818a80e7135477880730b8e389471c82cb16a62ebc260816707c63d44784806110aa09e43e587d91ace17f43ac82d9087a02ec4a688770506259447183ff07961d94481878d118e37ac4aa8621104a196c42f885909de0a9a039c63703220164463406b80662d4c0d98a3f0aa900fe5d6834509fe0bb4522860e807313040b384dd0e7a058402a88550d96062a019c02d12d62ebc1208e6316a61ef45d884c102ce260c7b985c70112097c1f18f511e1238947a0837312da077c0ec807306420cc47d9820b099e14246b38e39030a0b6416d81d50c7e02ec4a688770506259447183ff0a1a1884412803312563bcc77889030cde0bbc3c6894b0316215413d8059074204b41698727121a02f44724033805a25ac5d782411cc61ef42e3825f03be082c71c8e251762059c1988d6705b202ec4a688771e120f2c7b9896d1f663d441f18f4105b60a0c4b288e307fe260c5a9808903b2133c0c288750a12086c10a88251366196c481878d0066090419888750b8e022412f83e30cde233c4a5827b0b660efa019cbad0a420bbc42f8859065900b65d889831302171c4b5808904be028401c80a11762260c4c0896b06e600b41b9896b175e2ec405080331c7202ac5a981671ee6171c7a084cf0a16072448786dd1f66398c1988d6700d6182c01f81270462359c16c82db1c4a02ec31f808907c63d447848baf1e82074443a80050bb23bc411984fb0a1a238c28a862107fe21dc1e589b312061e342ce829d0452078c16a84ef10b2217c32d88251c9e047442d87b30b3e131a035c37312d62ebc5d880a1006638e40e481670156171c26786dd0662359c16c82db1c4a02ec731850b1f6607547b980891e123d04035850b099e049a035c30f00d60ff448888230dae03fc4a6816310ee3f04141896508fa1dbc4958825116e1882035c5c71c4a359c16c80bb1f663dcc1f18f511e122ebc1b98bad1de208cc28685150c4221dc4b283cb11c626cc1ff89030f1a04b43dc8832805b075407a8baf0982022412f85c703b202940d78649015201ac27f80a7175a1c4445f873f005a24e201cc039099e1734031403983b20dcc1ba81e700722ebc0d785470982022429c84010af624641ca80a7027620ec3244039811203a45d781af0a8e068c0d984c102ce097c08580cd00723ecc09d881b042e0884435821f00aa0382066c5c71c4a068c085881700162ebc0f381af0a8e38e40d984c102ce3dcc044825f1e123d041b98ef100720c3c09d83970dae085c01f822110d6087c4a6821301c2015402b81c51ace0b34053850d07aa15ec37386210822102c11b80df019a22742d9818f1f9a25941e5876508de1dba074c10f12850386044830f07320fdc0858b5303ce097c5d7875b020a038434f840b01d214fc330848b0bda0942082c3e503162154334403996a606cc5d7804f0eb60d5401c835907ca062c11b8239046a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb4023804f1282251c32987cb0fb217f4372404f975e130417d80550eb60d4c10f835a808f2eb45618043063610b40ba815103aa171c0bc818901f202fc5d8816701120dcc12f804705fa232463e867b175e023c3c482bd0b59011e5d68ac300ba05445d880bf04be010c129826d10aa15f429c853f0b8e022418d842d02ea07540bc818901f203140aa810b02ce0dcc3f38559057a22242cb873f011e20843298195008e12cc4764043801207540aa810b063610b40ba815102f2062407c8bb106e601445d68ac3001a00e41608bae80732ec40288bad017e004400781670112130417d805500921e24031813100860c3c09c87450e7e097415e829107921f3a006cbad058200b2004c5c702a202241b9825f0636142c3778bad001a07bc474812f0e0200e401681b31192013c02c800903aa1a240aa83090de61abc17b40098b8e0dcc0a886ef175a0034097802d1192142c12f80890e0206cc275808d032625ec00d8503012e057c4748bb1003e07f40b3831b0c920acc27084f50e22126c0a483f70d3e0c1c49e86250012032c09d875f0c6e0df441c81ba809f097c2e3815101120034097850b06e625ec00d850309d6025c046815f0e022ec40fe8167009e171c285825f0112003438081b311d20c6c0ea81550de61f5462587d8809f192415984e109ea126c1fb893d0c4a0642006c15d001a05441b986ef046a2eb2006c15104be02241ba8bb1175e1374245850b02ce01741b9800d009e012439e86490c0209240c7826d1762017412f808906ea059c5d784dd0916003402488870a7e013c28581fd01b60354230873f104206541ac806e831f0e6401783a3074e067a006cbb109ba097c04483750a1625ec0b381d10aea03fc06d800d05f601543aa415d82a20dcc3778bad046a00b20a5c5c71c4a047c05d8e390a2a25340458e4d1ace071c1984133845a075a090c293045d03ee42f823e81f3245c48740f5811208343d5806a81e701742e3815117623d0405a837303aa03e407980f5063638e471281210b5203ec05c80bd1ace0b6405d814b07d6127c24586f10be604cc093414b8cde2eb2099cdd70115049e7d98baf1ee63d441f18f0906ba238c1ff82ef0b8e389473185150c4221dc1dd89030f1a0a940f184b905a61ea41ca88590dce14fc29c865d093a0fbc41240fb826621342d4863f02422ebc02e85c702a202245d8837303aa0c6c12f83fd093e0bbc324825301da03ec25c82d3068e03dc37887a9049e14fc37384ab04da171c5d88baf05de12e4169834707fa097c044831b093e192407686f10f52093c29f884d01122ec418d846b0dea0e344938219095503ee02e80b502a22ec4090884d0b8e0c6c1b9849f03aa192412f825307fa022407680fb1ace3d047a883e31e122ebc24c835d11c63bcc29083eb1ee6398c1c6870101d20a5c09382a4826712645d640f780ba097c5d882530b5202242c188e501ee276c33b806c81f72ebc1778413013209e4137827f01f614e435c82890eb6130c099412191a61a2c02e815117620dcc0ea831b024212a40b3884d0296127c32483310cb213c20a5c84d024216bc5d6858b06362b540a4818f03761bd43b4814b02ba107224fc089093d12a642685af0bf1127e1fe838d0e1512662c8876a87a302240ee88ef03e207cc1e84493975e12e4169848689230dd44da436582160552132c1a10a8901761b2831b00ba1fcc0ba817904c912161fe837302a2248223cc7af00ba1afa238c86f07850d7e712859306bd11be02984c8820b04145d940e181c22eca236c8c7176509ce1398bb288d71e9c5d944658bbe2eca1dec3bd1765118e3598bb2889f28fc5d94449922a2eca099c1331765111e3b18bb2887f1c845d9406980d22eca216cc87176509261248bb2884306cc0d187d0845f108411743ef975e0cfc4c7864287870f0c20643bb975e3c2421643698d3a0eea1abc08906ae0da4089897f07dd08be32a822e887701f40e2442d975a3bcc41b41279c4a081443281270dd510ae2c78dd7023d10a64c989b287cf3d4425c84bd07ca0f9c31c41e389de269c26981e2884f12445d740759c4a18843ba8074883302c4060819e856f2eb425082b6866f068c3d786c3176103f607e8336848b101c122893486930d2436f430b90ca2682180c2dd06020c2c231441781120ff406e42a59f661e3415283e59f823ecc23e83e4845f3d54117440d9e820f8c4d042939c4a211c23f82928813194425b434b84be0dd2122cbaf0696230a02dc08904161c0402d86c904890fee5d586f50f0d0fe66f4806112a90fce036897287df11fc13488c082372ebc027811b082d0fae1b986ee81bf2ebc17780de87d30dcc1aa86d914dd0f962dd844703c50f7e3b2867482370d2c00d811a8133097c04c407d817a005403e429d80261e920f1c1e305390cd624a87af066a124a1ecca0311b50f563c88bb0878f21ec5d943c1863615421dfc6c717650eee4268698874b150c5d84185863606145d9439d82a211aa1cdc25f100d031e04480c717650e5e2138bb2872b10ec5d8438d8a6e2eca022ca4300890dee4348bb286ab0dcc1aa400784be001a1bac5c70a3d03162e380c486d7170437c435f8cca0faa041c5c701050d5615e898b07390cee2e38e25102d0c3628a8531061908a6426862b0fc908166eb820483c7) (ReplayFast.packedGroup 6 0xa843d88549077a05dc0c4404f87fa097c04480b9010a0b84025805d1762094c32483dd1221012e02e83fd01122ec405c825f02de13cc01e80dd01ca011a006cbad07fa02245d880b90012097c02e800d05c20ad4272884b07ba244414c85090a0a1bc4018804704de04541b082f50c920a843f140478012097c12b83f50f5e0592018c0b90a7e09fc1fa402f83660a8200ccbab00ba398c412862906d2216a006c00d175a0ff41cd803d175a0ff41f084e3176205b407f400d975a3bcc331805d1cc638e42e38e25001a188440b890510ee1cac7a083ed0dae2094185886507fa0e6c01e825f017200bc5d8804704de09fc00c8bad07fa0f8427140198c920a84127853900620062023c05d175a0ff4044800904be0c6c12b860107ea06cc15787b1099e0e4a01dcbb104be0282018c3fd0b8e097c28582bb00be1b4200ccf4100322eac147865c8033002418d87f302a62eac08583e10dd604040108019175a024c45c8f731f660ffc1fe8bb10f1a0a940f1885905162ebc20982ef05a60d22017c05d176200240b381a702ca0cc2006c05d176200240068de902ce069c0b28330801b01844aa8dd7023d00262e38e2504be38e402e8e630112002440b802f10ee14544a6883d0dae1ef46b380b9001a2eb41fe848505c100be7b98151016a00bc48185c71c4a002440b83e317623d047a8805d1c7200c405f80bd0172359c41e804311c600ec0048029175500ee5d683eb008e0a942da848b0de2049a018c151016a00bc481805d1cc6171c712800b04fa00ec0188009175605e40ba8623085a171c0a883eb0216055407981b303aa02d401789031c4a205c1f18bb11e823d4402e8e631ee60dcc6eb811f07f2163418688e3054a2ebc20982ef09ca16d43d4858105921bc409e84d08077012c01d840c809700245d5884d1ace05e40ba8623085a012c1fe810b0052055434180f3036603dc0048bab0b8e05441f5810b02aa07547b9883d1c4a205c5d88f41016a017471c82a50b6a0714378858d024d012e0048bab00522eb2023c0091349010e02e8e630b8e3894005827d00771cac4b282351de500c65d6800900522eaa017c15100122eac7a0810b005205542c683ba805319bc1b2400d80122eac337810b02a900260048029175a3bc40a88bb102ce02d41f18f411ea201747318f731c7200bc0aa81e7065a0ce4119800d0062139419881c71c9a253443b872b11c6010c05a8151006200345d8816700ba0cc40e38093005e05547b98f4100123ecc014810b1cc60cb471c8e4d129a21dc778833904661cac01d8231060a2eb2021c903054a08d4202403b84f2059c38e893f10ea12ec2888fc10edd00c66b38031005208d45d640319ee600240178155016a3d440a88f4107c6017473180291de2042c19c8233065a37ac28687e910ee1cac4718e390b8e38943108baf1e120f2c4d989030f1a3ecc1ff81e310b201d46eb81b8801b00a4006402f80522eb40178235005900be3708029175a0024561808906e600bc72681cf02920a1400182470fc21a3a017c05d1cc600a47788bad0cde0ce4119832d0c7e233c2c880091586010c0a88bb102ce022405a83e31e823d447b9837304be38e44a688770e56238c0178d670172139413c84730662180429f8539035a072c0e38559012600c425d804b080a1d141cb4031854a240c28884c1059a01c420980570a8e0d4c1a1402f80123ecc7b980b51ea205447a083e300ba398c0148ef1175a19bc19c8233065a38e44a688770e56238c1ff8deb0b8e3894030850d0c42209443289030f1a078c42c84b50136107c6eb81b880532ec40b3805d085a05d40bc802f005206cc0b481890662055c31f8a270b5627ac32f8702805300a402181510b8e0224216837304be0c6c24f8649071a1c02017c0290086171c0a88089085a0dcc12f831b005e00247b980b51ea205447a083e300ba398c71c85c71c4a00a43de82cb1762059c0168dd7029621dc13e896511c62ebc784837303660cc46b3808b0c42209449589030062115c152403182a202d47848f4100ba398c5d88167005a171c0148dd7029621dc3de8e391c4a06cc1988d6701161884412892b120605e40b4868300f609a412f837301120ff40768f5107c60b2c13e896511c604a45d782ef0982010c0048f73068a122c44382490c02021c29f860b04da1ae43ad88ab09260a92017c49f0c920e34380402982a20ff402180091762059c04483730052058401785d9061e138c07f803100ba2ec40b3802903660cc40bc81690d0606242168a2711a616ac4f5865f0e0500c65d7802d09820bbc370806713360fa2017c179005205a45d8816700ba06cc1988683031210b40878a2711a6011a014c151085a0dcc18d849f071a05445d8816700ba010c324833104be0dcc2e3808907fa03b421680e90e8e00ec4a181d9144e0f6c489804f082e021c2be806d005e00a40188629051e1a4c244818b0c16019421d402f81121924062816700ba0ff412f84170c0200bc051827b046a0c8a027ca27085a05d4322848b03ce05540ab80478b5627ac32f8702808705445d881670b8e0224216817502f20dcc12f831b03aa02fc0c480f900861c0402382f51331011e02e8bb1017e097c021825304da21542be85390a7e171c044831b085a05d40ea8179031203e4062870102aa)) (q (ReplayFast.packedGroup 6 0x18844128f0912560b2c14184f71762151c5d58fcd0112007c004831b0cb60094268842705a610e41b680d30e1e1bd40a485130a46155c34f80cb046e0eb47a8823f10be10f44318839126d00c65d68ef3006a0092011c04d000a171c12f80891c7238943de82cb00ba2ec400d80571bd2205c4a68e6310ee0a0c380800902ca1ebc7d9808d1f9a3d0405c8061175e16f401883fd1bae047c4aa8621104a25d4011805f000a097c2e380890e0206bc0468fcd00363ecc5d7805d1cc61ef471c8e251762015c6f48817129a21dc16582830b7a3d0403080311bae047c4aa8621104a25d401185b50de1017e1fa85b50726192418984f301ca105a026c04d0062001412f85c701121c040d681af011a3f3400d8fb3001205943d7804d175e017473187bd1c7238945d880571bd2205c4a6887705960a0c0308dd7023e2554310882509ee3d044ba802305ce1af42da86f0809b3d04002825f0b8e022438081b3035a06bc0468fcd00363ecc02e8bb100ae00240b2804d0a8e00dc02f89610c920db4385405f80ba2ec402b8f411cc63bc47b980258b8e00143de8e391c4a37a440b894d10ee01846eb811f12aa188441288651f820b2c14184f7004a2eaa026c05d1cc6171c00287bd1c7238946f48817129a21dc165828300c2375c08f89550c42209427b8bab17620ff47b98ef110ca00c42a380371f82009201bcbb1097201a421c86e680632eb417f8bae800f08540034025864a1dba011c05d1762015c5d58f7300c9006e00285c704be022404b84eb011a1c0402e8bb10046006c05c8009025e07f428188e902be085402b816517561ebc01b804d00be0094002825f0b8e02245d8805d009a017c018808d012e13ac097815f042a006c011850308b2126c34f8392804b138424784950c9212bc012810680bf2ec4002825f0b8e0224380808d025e06bc37884e109020b42026c5c7000a2ec402b825f01121c0400481650f5e2eac47481b301720c6c0dd86f5029224c42ab816f14ba10dc2488bae806f06bc0d980b90a7605bc13983f4800b00145d8402f97560b3c49489ae800b00bc0028009063600dc0d98614806f017402b8bab0172097c3398009063613141ce8ad50f5e18c419e402f975e00dc17780050f4602e4004825f0636017402b8bab005e089c026802f1802089c02e8005006e2ebc17787a30172002412f831b05ba07ac18c85570366094c03184b900bd018e02e80b904be00243d1831b0aae06cc1298057175619cc5d787f107f61bd433584c30a32104c3308098809b05240268037175e0bbc213404d8aae1fc40d986f50ce6094c209836f009a146423b866b098607ac49a405f975e0b4c07e402f800a02e40a487a30012097c18d8557005e067202bc0b902ce09e402340538b6a0262027c25f0b8e116c22a81d8809705a40a9818910fe090a01bc03717560014085804b175a22344fd81531161012e00480050636185201bc05d0172059c13c804680431e8c004824b02120caa00ec009132d00660858ac306f20732006c1a101c100160068009140600143d7801902d2054c234857e803300143d7800906361fca002c00d000a13940368bb10a8e0062002c005176201743848bab001a042c000866f03420732002c0b909ca01b45d8805d0e122eac00286f1110e02641fa803703660744049822104e5006611a8bae801706243f940059ee600340028bb10172013c0d38bab0f5e01741ee84e50a1623e42f8836d0de2026401880470366002c13782b90b8e142c0448bb10012097c18d8a4508a2112c47b842503ae297439886f504e60a0421b822305d62ebc1a8869e801702e45d8805d09ca0f742e3850b0be20db4378804704de013c3d78099036600c412f808906ea132447c83f7034e2eac00582ff0019002e5d7854700a611d405b845b0cda09cc11180d6800b0bfc5d8805d1cc6003400e80050b8e013c0d3812d026e015c43b8fb3004221d40258ef11c4a002c11984e502263d0471c8baf1e1225241e5876500be05bc0b686f11bae13242a382ad0baa047c7e083d50b1e1dbc32d86210031017e7d98f410226012c7788f09176202e402e8e63001a007400285c7009e069c096813700ae21dc1e5876507c60084712800b046625242ca83ff175e0b1c2098bab02161ebc1ee84e504be0a840188047126206b4137854700be01bc200869f0a0a01c4060873f06da13240a081d500c60f9a038cbaf0a8e104c5d5819f0586016426189ac80df2ebc20983dd011201bc284834f101901be5d7841307ba2ec41c9839908de1062036cbb100ba005c0d6809880cb3d047e0867f0edd018e05986f503f5017e5d784b112d1015e2e38e25102e2eac71c894d10b609dc2b7404f801a002418d87f302a605a431483d880970034025804f062e015c1fe8bb10172002412f84e512420a641b686490de20a843f1405787fa097c04480b905c20034027831700822ec400484e5061e024c14c839309c6072437882a10fc5013e02782791756097c1fe80890172037407180e501ce040c04282e1001a012c5d8800900ae017c00082f308361ccc085862e80bf00345d883fd0112097c05c808505c2012c06e804f01ce038c02b805f0f5e0174324809880bf002418d87f3077a05a40a980b280af0ad402e80b90012097c18d823d09ca0a6432486f10132) (q (ReplayFast.packedGroup 6 0x22402b8bb100620bbc29087af1c4a00146b3883d00ba398c16c80bb0fd221dc0218bab1ee6002418d8003006202245d882ef1756002412f831b0bae12e45618027000205dc10988810aae16642678035044e05bc3248239018a1b8414f8737100206a4329866b0bfa0dda01ac057176200c417787af0972158c18a8298804f2eac02b80310f5e042c3378bb1039a16d40f286f100d2007c18a829880073f0423e81a102920c942ab8827099e0a644258fb3062a0c0c3b78765004e017473185c71c4a00146b382d9017620f43f488771c7218845d58009119a0b541b38f090006215a013c02705622a94261860d0e720a8c02285f2804f017473185c71c4a00146b382d9017620f43f488771c721884001882508c90076004831b0c2a009c4fd8005175619bc00e8ac3021622343d180310b8e015c5d882ef0f5e213402e825f0366054c0b9818908d200041098035050200dc2eb861f019a1f04370859902de1bc41c3890100fa0d34485860b090e0a8c1d440378f46015c3d78bab109a0c6c3f886f5009a19ac0e985a305c614bc1bf82270882085a00ec05717622eac426831b098612e400e817303121bd4026876106fd009e02e8e630b8e38940028d6705b202ec41e87e910ee3bcc10287771756042c3d1808900ae2ec401882ef0a421ebc021884d0012097c18d8629006e0a9c5d5810b1de61e8c01883fd0b8e022402b8bb105de1ebc02e825f06361294250849d0946009c01880571762128425280050c522eac42685a909b21a044ef84cd0435009e0e689170c6a07e4000888302b606cc37086c9014a0764075809f07221b4c1308fb3000a18a402e8e630b8e38946b382d9017620f43f48877040a1ddc6f48dd703721e8c01885211762010c5d5884d1ee60c6c784865b08e221bc1ff805f144619e42ff8059004e102c144405f9e123ecc5d8803105de148402e8e631ee6171c0308f5112060f9c205878d11aa04840f140378632155c0d9805f1e12196c238886f00ca277c266867d006e002418d803100ae1ebc18c855703662ec417780051756213412f85c7089a172c031403780da01bc01b84b90d7a10e411380a500e2222c4164071817a00145d5884d0c52015c4ef867d099a2ec401881d30cd607bc374851906e201e406f406f9f661a9c00286290f46015c09681370b8e38946b3883d00ba398c16c80bb0fd221dc0218bab109a3dcc18d8fc10fe2086c0c381d315761824350845e80db015c5d8803105de1ebc0028bab109a0c6c146806280cb2eac08580090f460c6c01883190aae06cc4ff82a707fa171c0448bb105de097c28b84d91206073400088830ae601941ba844d0e0e15ac285896d012203fc229830080cb3dcc1528a870e51018e2b089090fe2130c09a405f854e0024061405780120c6c02f8baf00ae171c71280051ace0174731820480af015c2628f4080bf002418d87f302a605a451381570c0d015e004831b0fe6054c0b485c71c4a00146b3883d00ba398c16c80bb0fd221dc5d5862907b2119402b80050c5200243048a2307e2197c4f6405780a60024513843e80a7017473185c71c4a00146b382d9017620f43f488771de61ddc018852100863dcc784865d0cb61bac238878d058a216431e85db03c500ee5d88539007500861bd88cf00410136426831b0dea065c0a6814f08c500d6044805d04be0c6c36d815b14f20dd40ac87c10c1605bc37884c900f900c65d5810b175a19bc26f81a10399008e0028d670fd63c245d785c71c4a00146b382d9017638e431087e90851007e004831b133a155a00ec31b1756099430e400780120c6c30a40059ee62ec402e80b904be00c412982791bd2398c2e380050f7a38940308e39000e209431089551bae047a003c0b9000a2ec4003801f0b8e00c412f8bad006a05a40a98469009a3d04285850500ba094c137827f0a1216cc7d98ef11c7238943de82cb1cc608cc19d894d10ee1cac13c8865081a0ffc011885f0dd61e340f1801d10b101365d689fb175a16643ce4035800e133c004831b0292155a018c0070012133c18d81b30292155a012cf410c9a0e1415440239c72171c7128dd7023e163c31088250cb60bfc784401f803e2ebc2908bb11e12001c267805d1cc638e42e38e25000a1ef416580090636015c43a8817129a21dc141896500463d042858fb3004a001c284850500ba2ec400f8baf05de02e412f80311762007c5d789610b6a1922018c25304de09fc35c8426804b3f040a4855702d2054c2158f730c4220942f4892b07aa1dbc32d8ef308d20072011c0090636008c0d986148047007c5d7841317620bbc003805d0172002412f831b04a609bc13f83fd0a0a14241c784e50d72103c2118797177a131416684b100d1007e00384cf00ba2ec405c800904be0c6c02b81490fc62eac2ab87af0366054c1508673044e014c082401b835a05b409e40078b8e0014003800904be0c6c30a81b301121c02003c05d1cc62ec42e380050012097c044870100363ecc02b8165026e04b40268023000e01745d880571349001e002825f0b8e0224380800902ca1ebc0468fcd03663d047b98031000a097c2e380890e0206bc00481650f5e06b47b98097000e06cc275808d1e82007c77883fd062a0e4a00fc3e30b8e00143de8e391c4a37a440b894d10ee01846eb811f12aa) (ReplayFast.packedGroup 6 0x2eb400d82e7089e04b409b8629000a1a943e08445001e289c2d281b1055e0a64008400f801a3bcc5d6866300ba398c2e38e25000a359c16c80bb0006059c3d7829d00360b9c3e08dd701161fa443b872b1c721884007844508fa3f04126827b0d4a096c12f82a109963ecc5d78f090982148449983cb0ac6029c05780a9094600647848baf000601747318f73144624344af833f0529006600c8e390b8e38940028d6701161884006805d1cc6209406886d70f7a033c07782aa803302241fe823b003224741cf401b8006059c0068bad0f5e003c2278fb3025a04dc779805d1cc63dcc2e38e25000a359c16c80bb0012097c18d8e3903ce06b4280825b0d4a09347e0808904f611f400d806703be08e40ec85570a0a14242d98011175e3c2401b84c105de25141d08dd70ac6022c25586210fd207d443b83cb003e101c51189df121a046c4af82c7105e196a00fc05d1cc6171c71280051ace0b6405d808b0fd221dc71c862108fa3f043148061063600640ed88250372393c32587671bd61ed456784cd088d006e001800d175a1ebc0b38501035a0014352844f0c520c6c24684c309822ebc51385c3022e179200ccf0907962ebc31480031ee6196c3ad88bd12bd0046004831b0aae054c3148005144e16940ab843713de1f1432f8442801f1ebc0068bad0006059c314805d0012128421a8baf144e003c0d68431109e09340bf8334801f017400181670f5e0a740068bad0f2610bc24587c1004e0fd2006c0211f66008c2e380890006059c314805d1cc63dcc71280051ace0b6405d825f063600bc3d78137025a010c11a8baf1e12375c561808b061a0064006801b001e004405f82f105f60154024816b003e1f0447582291de21e8c065865b1e82119c203811d07c600c41b1856910c500c642f823f1ea21dc4304812b07560b9401c81328037003411a8f0900ba398c2e38e25000a359c16c80bb005e010c5d78dd701161fa443b80190bd20c3400181670f5e0a74010802301120e943d481ad02c614040da801b0d4a03143708ef10cb60f0c5618fb30112097c18d8149010206dc7a08031021a223c08c861302e20efa006c0190b8e38940028d6705b202ec11a805d1cc600bc0218baf1bae022c1868ac30006130478487af0042008c0b38149001a0af445980350cb63bc417783150ac500d602e8e630b8e38940028d6705b202ec04587e910ee17a47d980891ee6097c71c83c3054a1bac48180451e820f541af888f03721c042bc8dea801b08d4784805d1cc6171c71280051ace0b6405d80431bae022c3f48877003217a41868021004602247b98e39001a00bc0218235175e04b409b802100460224004831b07fa14841c982410c2a054c01a400d9de2196c1e182a50dd6240c39280451e820e4c1af8403037200346f54019846a0062022c009063627ec30a89070095010e11a800302ce00bc0108023008600bc3d784cf175e007c00184c11e12171c284850500ba059c14e80211f66008c7318e39000a359c16c82db1c4a097c3d483a5036a12342838017035a058c0a28ef1014a096c0e78dd7046609ec2d98e4d0116052c27d862110ee20941e5865b08e200c47a0888d0701010e2848505099e04b409b87af1f66000c02e8f730012097c18d8fc1029211f42ab81b302d2054c133825b08d209ec2d980351e8200dc4cb876e806f017473185c71c4a00146b382d901760c346eb808a806b0524784862900ba398c7b985c71c4a00146b382d9017638e416d8009111a0afc46588a71ea2240c50c82a50ece253443b828312ca139c2f4882512de1882018cf7307fe002442f86eb0f1a078c4cb8858803f000c260816700ba02fc17d88eb003d00862e380890c52002412f831b004202241a5800302ce01743d7829d0a3608d45d7402182ca1fcc010816902a611a4285873b12da11841c940238112000c0b3805d046a2ebc01880230f5e0a741a5851a804701747318021104e3d047788022806308d401880199406000c02e8e63000a359c00485c71c4a018418d8e391bae2b0c2cc808b0c42076c41281b90dae1ef46f5801902a6180c11584090e821d3c39a4019821619bc0018baf098218a40048469003227bc1778244806300bc3d78a03000608d45d784c11e12171c04481670c5201747318e25000a359c16c80bb0012097c030831b1bae2b0c04587e910ee17a4495836b1e821e8c44682a7048211a445888a71122113c1778407069a155c537810f0eb623540d982670d920a4c0c18872805f280c314800906361fcc1de819b0311009e0d68bb1035e0b9c001816708661e4c0c084f30a7500760d781ad000601440578344800700145d5884d00062ebc31d80aa8007007401885c7104e3ecc1f180031de63d041fe805717620bbc29087af1c7238940028d67107a017473182d901761fa443b8043175621347b9831b0a3a08143bb886506160ffc37a89a51e121974029865b0dd618241ea878d084212e430f85b503c61f0424582d702de1bc440984c90b06026c49083c500e6211a001c02708fa3f0400e80310b8e209c7d98057000605cc0a981691e8238940028d67107a017473182d901761fa443b8043175621347b98205005e21b4784892b0edd009e00e8031104e015c001817102e6054c0b48bab0cde073436a8a870425000e00e8f410b8e)))) (q (q (ReplayFast.packedGroup 6 0x66001805d001e00145d88645043a0dcc0088baf002a2eac01f802d0982097c424853904e2059c09f86e1059a0f5c0a4840713d605f400988e708910056002810b09b20552008c05d176200140078645043a0dcc00a80110006097c5d582711092059c01f84c10a7204fc10183330e950056001800f0c8a2ec41c180bd017e004400a800300ba2ec42e380110622359c6f5850d1c4a0184731801903b6375c0dc40198006017400780050c8a001c5d8831108fa3f047d98f73043a05447a08e630b8e38946b382d901761434276851510ee3c1c495876e802b149c001805d0b8e097c5d588490a7200fc0b382710112068c3d486b7063e051c0ca8321005611240e880b101921052009c0031756059c138825f0b8e068c2538089099e031c11b806b018a0f6c10481ed097e18da008c00300ba003c002864517620c4451389eb109a197c278400f800601745d883110636171c04481a304be094c2f1885503d22eac0ee84cf001e05d40c2863f0022000c02e825f0b8e2ec42f18bab0346022412981e903ba003c05a81ff06e609a4100827504d6129c1e983db07120e2c01480d880232ebc3b687c90719003e001805d0b8e068c12f80891762094c0f481dd099e1f8a003c0030b8e02240d1825f0a5607a45d8800300ba097c0448375000a068c1298645017e02f4245853b0566143c5d78383044a13d2002c0030636017400281511762097c2e381a3011202d403b817502f20dcc17e801900060c6c002815100ee2ec40ba817906e6171c0d1825f07fa00445d7800f119e11a40c481e701f2127c48f80070389003e0018011175e0174002815100760ff412f85c70346129c0448bb1016a0dcc17e80130036000c02e800506e602d45d883fd007600445d78013090a0c444ed89e302ea0bf4267818502461c0c00781f303e211fc01983d2801f000c0a88bb100ba068c12f8253175e171c24283fd01123dcc4ed89e306e6077c00a800302a202d41f18f411ea23c245d7835d11c601742e3848507fa38945d883111ace0b6405d8e6307c20e2c0778dd703a2022c0948515001e21dc1dd8902802b138c24580a5034a044404a8015122611ec241401b80d61c2c38080c50e8e244c052820907b614fc2cd4019975a233c4648469031206145d781e701f208e438083d1018a1f6c37081e903e607c400383d3038a09441ed82cd044e0f3412a84110a72083c0c684b1053604fc02c846c8027000c12f85c70346129c044826b04ea07a410081ff03ba0f4c1ed838b01b10046001831b00ba00140a88089176205d40bc83730346097c46981570312079c07c849f018a122c0f48252801f000c02e81511762022403b81a304be0ff41f582a50b6a122c0e2825309e600f41f94005976200140078baf11a62344005400f8636130c26084b917561bd4092817b00150026044871b0011001600288d311a2002a003c0bf0091001600182fd00ba171c0d1825f001e0224002819904161c040d284cf1762000c2e381a304be02240f086e104d201dc2538bad07fa2ebc003826b04ea1ae4008803d038a0b34157889280232eb41fe8753064e129415e87f8800f000c0d1825f04a6122c2a48a4505d90016001805d04be171c0d184a7001e2eb40448baf0a423c241ae8ef305fa389473180111f66004c16e8bb10622359c7b98dd705b2022c05d851510ee0f2c00c800305fa003c0098bb104be2ebc5d682dd0b8e068c25383fd011214a43d1801b0006097c5d78bad05ba171c0d184a707fa022417e8209000a1274251840b11aa074400380ef03860e4442e401b83ba09a43648391070a237c369832903a20b1c4338589068e2aa44a9880f0ffe26544f640199e8200ec00a8209000a127420588d506820744169810f1f82081423e865b07bd0056001825f175e2eb416e82fd0b8e02241fe81a303ba1b2426780150082001c0e18752802b000c2e381a304be02240f08bad0076129c1fe8baf03a2208c16388d5056a02741b083b1068e0ebc01e89530efe1322009c0030b8e068c12f806b099e1f8a008c003175a068c12f85c70106013c16e845c801f233c466800b8636002a006c00304be171c0d184a704ea09ac1ab85090b65002600181a304be171c15b81aa800f0bf415e88e10da5001600183fd0dfe1c52001cbb10c52002418d80070006289c4f388d311a206243f940038292001c0048005175e00345d680030a920674267808907fa0044007853f175e171c0068bad0a72001c004816504be1524267808903ba0e8438082ef000613040b3862900ba02f40238013001a2eb400a8baf0006001417880fe80270914362865f12e61d6a008c345055e0e4a002c1490b8e02241a5800d175a0024003831b035a004c00785390a7e2ebc00182f102ce017471280051ace0b6405d825f1c7215240ce83c70ace133c7a081290742375c0458127175e0bbc07483b30771003e0068bad175e000c260800702ce002412f844f02ca15240ce83c1099e022411c800f001a2eb41fe836d0e15003e24580670919001e0068bad0006059c02e800906361ebc14e844f0036003c0d980070aae133c00887af0006059c02e800d175a006c00781b3000e0024227831b0aae133c02883fd011218a412f8a27099202fc01e84f307e60fd2008cbaf003a24ca007c05d0006059c3d7829d001a) (q (ReplayFast.packedGroup 5 0x2eac5d6866f001a02243d781a31762001c5d7800b05f2029418d81e9018a1b24267849703120c1a006c007001e2eba005c00300223ecc02e8e630b8e389412f8005102e11e46b3850d0a2a21dc0038f091de20f2c5d6830d175e2ec43d781a300ee3dcc00a81e7002e05b41ca800b014a3f04006847d0032196c1ea895f1e82288c33881530f310066001805d04be00142e384791ace0cdc7128e63040900560018ef1000e3c2402e85c7000a11e46b3825f066e389473182050cb62eac5d6866f00ee004c1b6800117622ebc7b980111f66205c286851510ee0f2c186812d026e11f400a82bd111a1e3c7a08fc10b0a0f543b78f1d1e3e0ba4304895b037e006200ac00300ba097c0d18011175a2b0c2e380890102052477880071e12001423c8d67066e389473182050cb62eac3378077002600047b983e31f66205c286851510ee0f2c186812d026e1ebc07a805b116608c4238886f003605c406587a3047209647a0829f0d06073442f8aa1047e0a1c00a8f508037000c56181491166017412f81a30b8e0224040800508f20cdc5d5866f00023ecc71288171ace14347318007061a2ebc5d8812d026e1ebc46e87f9110a1ca434181cd0dc22a8c0ec8287002a3d4448182a50872009407d401983121f7200ac00300ba001423c825f066e18145d54013800600145d887af00ba122c03f4011800e2ebc007c00300ba097c0448375000a2ec43d781a300ee137437887c08017000c0028bb100ba1ebc3228683000201fa003c003000e0174002825f066e1f32003c003000a01743d7825f0346089c19b8bab0c5a16c44d740058006001402e85c70346097c18d8bb10622003c32280bd043a001c4f381bd080e28a45138baf0026004400a800300260c6c3f987c30f8e1f240f481ed03e20f340a487e305020b4c1668739152604ec3788a59098607042b98697103a002a00ac1490acd004e001831b0346097c2e381f30292159a008c00300ba00145d8800f0c8a001c4f38a27175e2eac13885fb0b8e097c4248539002202fc264814302ce130413180130006068c16383b7076a081a009c03f027e0c6c0d183cf029207c42b3401180261f8a003c003000a01740038bb10622003c322821d07c63d447b985c71c4a359c16c80bb1f66097c0308e6306e605447a08011175e3c2400a8bab1bd609c44248167007e130428685390a2a0c3409f887711c60ffc6eb81b903b624ac481878d0036000c0088baf00ba00545d5802d001e00642458067000e2ec426080050c8a08741b9803f04be212429c827102ce04fc101874b0dc2101c19789eb133605f400983550ff1006e1eb82d307c9) (ReplayFast.packedGroup 3 0x21dc10285e9001a3bcc32d886f061a11c45d58f73002e002c2da8bb0802f0f541528f4112061e6405685a90311003e0068007175e2ec400582ef00110036001805d0b8e001423c825f066e2eac33780071e12398c71288171ace143428a8877040a17a4005830d175e2ec421687af03460034299800f1ee60054152890305be3d042e981890292033400086e103ee029200ac00300ee001c5d780051762002c17787af0972187c2da80128023000c02e800508f2288c12f8337175618a42ff400d80061c94174805d0b8e001412f8337175619bc04481a30c1206243ca87dd099e0842005c14900060174002825f066e))) (q (ReplayFast.packedGroup 2 0x235c00840138006000403b8012801f000c02e800b000a2ec40038baf1ee6003477985c708f2359c12f83371c4a398c1028f09102e143428a88770a4217a432d886f12060c3423882ef0012005415240018006003c7d98001000e2ebc00585211e12017473185c71c4a097c0028337102e11e46b3850d0a2a) (q (ReplayFast.packedGroup 1 0xcdc40b84791ace1434731830d1e12145443b87af034608142f4800d1de6196c00080a510aa003c0048fb31ee6004c0b6831d072a0f547a087a301e2) (ReplayFast.packedGroup 0 0xc0038baf001614840028bb105de01742e38e2504be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000802000a00000000004000004a000000820100020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000802000a00000000004000004a000000820100020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000802000a00000000004000004a000000820100020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 44, 53, 59, 85, 87, 90, 114, 157, 159, 173, 183, 219, 229, 231, 234] 0x4a00800000000802000a00000000004000004a000000820100020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

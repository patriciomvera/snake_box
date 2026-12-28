import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1622bc56891)) (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1857032aa)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xe616c2b853) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c460881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1d22c454889)) (.fork (leaf 0xc214427811) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16625449883) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a23346284d)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1161f7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1aa1742a845) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1508f0)) (leaf 0x16e2bc53827)) (.fork (leaf 0xa213c26849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e22c457891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18bf102ae)) (leaf 0x1da2f45682d)) (.fork (leaf 0xea1742a853) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1762b45588b)) (.fork (leaf 0xae15429813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f861) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10e1a1) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16f6d729e)) (leaf 0x15e2a4538a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c43786d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2c45682d)) (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2984b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 61 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x15e2b45588b)) (.fork (leaf 0x1a214427811) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de2bc5382f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 87 [83, 119, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x151872)) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842c821) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x114197) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x181efc2a8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb615429813) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619c31843) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa334628c3)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f86e)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2dc59897)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xe214427811) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x102131) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x63e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(finish h)⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1736df2a0)) (leaf 0x1131a7)) (.fork (leaf 0xe21442784d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e22c457831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a232463889)) (.fork (leaf 0xe21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1742c855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19422825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x10d1df)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 63 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1548f8)) (leaf 0x1d62b45588b)) (.fork (leaf 0xb615429843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da39471865)) (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda1341680d)) (.fork (leaf 0x16629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1706d929e)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822c457891)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c32849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15787e)) (leaf 0x1da2b45282d)) (.fork (leaf 0xe616c29813) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1762b4558a3)) (.fork (leaf 0xae15429843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043f87d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18e31461883)) (.fork (leaf 0xde1a433827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427849) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12e25449883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b9)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023846f8d1)) (.fork (leaf 0x15626c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b43282d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1558fa)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xe615429813) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b432863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f460881)) (.fork (leaf 0x1be2844f897) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62744d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x13e23c4580f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca354648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x185703604)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615c29813) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe16c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xce19431843) (leaf 0xced96242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1942682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x172ede2a0)) (leaf 0x34c3985b0a814e28843026)) (.fork (leaf 0xc21442784d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19231c62889)) (.fork (leaf 0xe21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18c7112ae)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15429845) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d432835) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea1b432845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b616c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x154878)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1a615c2a853) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744a893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xb215c29847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16fed829e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1da2c45682d)) (.fork (leaf 0xe616c29843) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d432835) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1b616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3346284d)) (.fork (leaf 0xf61b435863) (leaf 0x129822))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de2fc5788f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x1722a453889)) (.fork (leaf 0xc214427849) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x10218428821) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d81d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1642a815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33837) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023846f8d9)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15587a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xe615429843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf61742d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f8ee)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1568fc)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe615c29843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc59837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1a21c42884f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de2bc5388f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x173ee02a0)) (leaf 0x1161a7)) (.fork (leaf 0xa213c26811) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b3)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb215422815) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x116a2b)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1762bc558a3)) (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e861) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x150870)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224447889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822c457831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c32829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2b44682d)) (.fork (leaf 0xba15429845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1a432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b616c2981b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17def42a6)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xe615c2a853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3746684d)) (.fork (leaf 0xf61b43584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a631c61883)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba1542681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x19222424809)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1722c454889)) (.fork (leaf 0x1a214427849) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a26c4681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1642a815) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x184f022aa)) (leaf 0x1d62bc5588b)) (.fork (leaf 0xb615c29843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda19431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1722dc59897)) (.fork (leaf 0x1b61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822c4578ad)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x374a237c3b91ba111b61dc8dce88d70ee46e643d787ae36da234c3d71b69119e1eb8db288cb0f5c6d8446387ae36ba230c00b1b4d117e1f88d5088bb0fc46a7445b87e2353222cc3f11a95115e1ec8d2e87d30fa468f445587d234721f5c3eb1a210fd61f58d0e87ab34041fa83d519e5114e1fa8cee88a32f244c7444f9792204a04fcbc3013d10f65e580b70877143c093443990f631dc43c44378f1e247a21ac44306f510ce5e785f308630e6c201442f873e1cdc504872a885b04ac5e5442b9d7e000476043ff93e627dc5ef43fb97962f3c028840b00c204aa1f9cbcb024e00ac09643ed95de2bc41be43dd9a4e34a41edc74117a102ee3aa80bb17990f5e6d583a11b590ee66e48dcb031320445e6818917a50ece6dc8c211b7506de6f281b71bcd0ec66eb83a51bb1046e6cb8d95183235aa089cd7f02263602005c00b1b2235fc6c083af00160fbc1f88d91023635046a88d6300160fc41ec8d910236364c6bb8d791ad6357c6a783fb1a7d0ebe6aa8c151aad046e6c08d7f1a6e302469c400b87fe046c1f88d5307de35141f68d3507d234941d983b107720f5c1ed83af0016418c8308cb48017002c66143af875e33421edc3db19b50f5e1eb8ce887730ee467c43b1876234221d9c3dd1a2d046e1f883ef07b20fa41f58d671ad235546ab8d511a82350c69b8d391a62347c688811b07aa0ecc6788cf319da33840f28cde8237340467d8cfd02360fca1ffc3f107de0f646bd8d7d1ad60fdc6b18d511a860fee6978d27180234a21fbcd6b1aaa30446ab43f587ea33741c48cde87eb0ecc67043f38f862f2a1f8cd47074635221f7c3d907da34ca1ecc3ef07e20f641ea83b31a06341467e8cf119e633b467081e319bd0fc61f58d1287df0fa469043ed87da0fac1ee8d1487db0fa469143eb9a16000c68643e99a320e7c68d43dd87620f6468343b187720ec467b43b987ae0ee467343d787b60f5c66c43db87b60f74830905f19650f760058cc087b70ebc66743d987620f5467a43b187720ec467243b987ae0ee466b43d787ae0f6482f905d19610f660058cbe87af0ebc66643d587620ecc67143b187720ec466a43b987720f5482e905b195d0f560058cbc87730ebc66543b38762334c1d983b920b2415c65543b9801632e21d9c3af198d0ec61d883b320b6416465643b3801632ea1d8ccc9075f2f1c662400b978632da004c00918d6002a1d6c00918d2002a1d5c00918ce002a1d4c00918ca002a1d3c00918be002a003c0091882002a002c00517de001a1d2c00517da001a1d1c00517d6001a001c00517d2001a000c00117ce000a1d0c00117ca000a1cfc00117c6000a1c4c00117c2000a1c2cbc9178a2f6a1bfcbc717862f621becbc517922f5a1bdcbc3178e2f521bbc00b178200221b9c00b177a00221b7c00b177600221b5cbb500150d9e5d9800a86cb2e94005436396aa002a1b0cb5300150d7e5a8800a86bb2b7c005435995ba002a1abcadb00150d564ce800686a7266c00343519332001a1a5c995000d0d1e4b78002867f25a4005432d92ce002a191c96500150c6e4b1800a85bb257c00542d99042001a16ac81f000d0b4e40e800685a3206c00342b99032001a15bc7f700050ad63b6800685331dac00342978ece001a14ac765000d0a463b18006851f1d8400342818ebe001a13dc75d000d09e63ad800684ef1ca400142698e4e000a133c72500050996391800284bf1c84001425b8e3e000a12ac71d0005094e38d8006849f1c64003424b8e2e001a122c715000d090e3898006845f1c4400342258e1e001a0ffc70d000d07a636e800283cf1b6c00141e58db2000a0f1c6d70005074e00386d50009074600386d30009073e00386d10009072e00386cf000906f600386cd000906b600386cb0009068600186c90001067e00186c70001067600186c50001066e00186c30001066600186c10001065e00186bf0001065600486bd0015064e00486bb0015064600486b70015063e00486b50015063600486b10015062e354800883031a9c004417b8d4a00220b1c6a30011057e34f800882bb19fc004415b8cfa00220acc67b0011055e3098008824b184400441238c1a0022090c60b0011047e3048008823b146400441158a2e0022085c3b1000904161d6800482030eac00240ff8752001206ac3a70009034e1d1800481a30e8400240cf873e0012066c3650001032e1af800081930d7400040c786b20022062c3550011030e1a9800881830d4400440bf8342001205ec19f0009028e0ce8004813b066c00240998332001204bc197000902560ca80048123064c002408f83220012045c18f0009020e0af800081030574000407f81aa001203ec0d3000901ee068800480f3033c0024077819a001203ac0cb000901ce064800480e3031c002406f818a0012036c0c3000901ae041800080d301fc000406780fa0002032c0750001018e038800480c301bc002405f80da0012025c06b000900fe03480048063019c002402f80ca0012016c063000900ae03080048053017c0024027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x34aa36ec6dd1a751d8e5e680b7068a0a723b0d005200e17fc5e9475f84e2308c13a475d8bf617b45ee475b82e602fc13944199e5e106479847599cd223b473547579efe29ac7c047559cd223cc735474795462a1a3a1c3f306fd1d061e58a868e5b224c10f8385000a0dfa394cea506763a8a393ce771cf239a47358e5d187a3952392cf2f13da3cc2391ca6f17bd1c8646b8bcc8e3f0e6c2c346d589c21b541c2471d81ee1a5c185471b970a2dfc5ef47198b3e2f7c5bf8b728e2f2f3c1db85090d651c565338a6317bd1ac61bc858d0ab916065e680b70cde0a72230cb7314022f4222ecbcd05560a9222bc1b506260c1a204c6e913650d0e417883506f90cee19d8343179a256c5e5424986320c02123c249048e0dea1fbc1b506010fc62048bce87df210c422837c87b316045e943d78bfa1ac21dcc3890dbd0ece41f883906f90ec65048a0506f904c65e5842d180e04c2089cf2f08523cc2088ca89193e2a12005c3b30e2a0ec41dc83e91b8e0f5c22e845700160f641f783f11b4e36546d48d5507ee04446ab8d970f3234a2088cd2f1a86044c6ab8d551b2e365469b8d3902221eec5e541139aa234fc6a78d651aee044c6c6445788ae357c230811b1ae51176230811b08ba35dc6c7800b1b511c560db8df08767380c7008715076637ca38ac3e91b8611c423e8469836e37ba1f4c4690e2a116c6c783e908ba35e238acda508b636246bf8d811b46365c60d8d9488b70fa46ba8d7307ee0fae1ea8d5a87d30f5422b8d6087ab116c38a871707d20fac38983d48e2f0f7469647158dba34f2389c713179633f43848cfa8e2733ec02e8cfc8e233ac40038eb28e1f3bac0028eec8e1b1c345e58fad0a2a3eaa386cfab0a223eb2385cffb16663ff2381d045075a411a22fd04d0012413a22ec4571aca117c36e83ef1a81115e22e870307ba115a381c6dd1a7d1be676f8bd3073a3b7214ec29d17991bae28f809c8dbb34dc05c8d388db736546cb87e90fce0e1236ccaa30daf1b9c4d946d592fe26ea369caab15522f7a368c001077a0dc41b446cf8ee61b9436f46cd941e1cd439546cb902e2b5c4c846c98ee21dcc1be45979fc6165c7f246c790ea0ae412983848d872f443618ca114750a665e5828f05321f3a362c6bf12021512361ca3317a11b061108bdc857321c415c88748d7f240c48284e08d7b2f2c4aa88710b4620343a383848d772f3433786750d732f3433980af06fd19d65e6817f0ce91ade7bf8f8114ea2f4212fcbd1141e097c5ae8a348d6b087c0ea4435887e10d2153c2a717991ace5e7849d06fe014427a40d38912034c24746b1873615f2357cae515ce0df2356cbcb0fa209ec354c7dd07091a9e0b7820703b91a960c2829c8d4708b4042469f8a46156c34dc58d0b1e0dfa071c0e301ce0dea340cbcf081210345fc8511179519fe4f889fb070919f65e88a39193628ea13dcbcb0fa209ec3e6467b97a6024405f85828cf328d45e84675855a0a92339c29d05460244336c2af06fd199e5398a77070919865e883850e6212dc51d452797a6149a32fca7314de29dc1c2865d911a2f7a32dc26f17fa09ca32ac58f02e21572328c58f02e2157a327c39b179d19365e983910b1a19262c38c250b01191e55b8ac117bd017602e870b179d190e1c884a9091519063f587ed17bd18f639a87ae8c77023c1bf4519943a146231bc777152118be3be8a1d150d18b68119025171a2f42315c8f511de2f7a313c87918e621da312c8f917bd101e2038bce8c47387471946219cd20acc735461f95862a4230ec97f070904be0978bca8c3728f45e8459f972a167a30ac72d0a69184e5e5833d0261184680783a92021150e496893f0c1a150a2a7caa30a9d183e13c82910fb1183661c83008c1704c45e54609870a181e4bf8a3c8c0b25544ac842c82572e545cc854481772f2c602812a817302e405d8bca8c073d4c7b345f790562d1458b45ef9f6a0e9c7db45d1a05e17422f5cbcb067a04aa2f2c8e11799176627089b88b5f16bc81c45d18b5e40da288cad10a222f3a2e3c303186e0bfa2e2c9cd1369170e3b8872a8b832d1458b45bf90fe220c5ef45919fc616447f245b193c631dc4f045afa0660eac81a45a38b462f2a2d6c9a313b916ae45a88b306f9168e3e68c830f9d167e5cc8bde8aef22c4457837c8aeb1df43d74565979a238464a88d88a9f1ddc5618a888a8f21c464588728a8b279c4f48bde8a8724fc275454197262e5c5ef453f93b22f3a25cc4b917a114d650e88b10efa1caa299c583189a161228dca1315762a3a28cca1b06f9145e598882b0a1b2d1458b44f5979e102c62584068817102c5e744f387561a021e2c33d06110eee1dd83b506f502762ac8561013a16341bf43bf878a0efa278c5f50bee21c2277c315046a0c12275c229061113961848c3b0605138e47f84e193d627941c244df8a4218ca26dcab5157a2f7a25bca65096d136654d8a9317bd12fe225844d06f512e61a98a39096f29a41c243bf877e0dea25ac135026e0dfa259c449088e0dea258cbcd054e309c151449f93be2f3a1a9cbd1146a0d4c51c449d8822105c1bf449ba0aa4192215c42b1d9512662158ec8892f10ac763448788563b1223fc42b1d850ec61d88de288fb0ec46f0447b8762377a23cc3b11bb911de1d88dda87730ee46ea44718772) (ReplayFast.packedGroup 6 0x135a324c64917a51a8e05a808d0d4522661e883d306f5220e2a288ef09c121fe7c68f731eaa3d7a1bac375102b2f4454c867890272f4c33781850af920467ad8f7490173d6c7b748099e6a3d2a22ac4551e3d20167848f1e8e233c24792470f8e221c3a401ce6f1d051cb67378e888e5318b472c47139c863962385ce431cbd11de23b8e328e0737dc70741b7836e382237ccdf71c111b7636588131f091b2e36588111ee11b2e365880b1eb91b2e23f88091e9911fe23688051e6d11b622a87291e411156365845508da11fc76a46cb8df23c2a22ac69d08aa200c74d469d8cee1c4c74246778cbe1c2c738465f8c5a1c0c72d462d8c5a1b74722462d88ee1b2c71a447788d611dc70f446b836e11ac70541b788c606dc6fc4033801e00341c48057077600ca30ac88b042e1cb22e1ca190e660e7c453874f0b8518461cf87450c290b3e33b82ce859b1a7416642278d3a089a1eac3d510290fd61ea8d8507ea197c6ce446387aa118c3088d868a2b1454316486f9fbe3fb2435cfe11fd521a67ef8fea90cf3f1c7e848639f3a125a426cf7d1f21211e7bd8f90908b3df47c748439ef63e3a41acf531ed120c67958f40905f3cb47a0482d9e5a3d0a412c47b1e2910ae747842a90473a4421548219cce39ea40fce651cf520767338e7c903738ec72748199c7a3942005c00b1c55205e0058e28902b361423143d5902a0f546ae48159ab235c222fd03d08bd11f681d845e88e340f48204469a0764102070c0e11c25114e0708e10801703840058e1487d3114c6fd40e1902a11a423e847101c20fa46e2481588a637fa3b3c4531bf9117e81f845e8b5f40c42d7462da03e18b2386d01b0ecd14567fb851489333fcc24c44979f52125a243cfa7090d17be7d285ef0e1a3eba2f7c5ef1f71204e7b688119eb2202e7a488099e66201678e87298df23c1a23dcedb08f511e676c847888df3b5c237470f9da611b237cc47f0e521c3c76886f91dc11c3e3878eee8e533be477d442b9d4210aa232ce9f08c9116674e84588e233a6422a447f900611fc3888e970e523a9a388c7111d69200e74087139cda1c2e72b87039c821b7671886cb9c3611de703846b836e37d2231cd9b07e906de32f81b708ee11ac6de8d9908c506de0db8de88cbf360c308cd591ad90f7667683dc893733ac1ee445f8936117c381904a88bf117c829449b8936184438190488c23117c82845158a2a403438590028a2b184480b44998932402c38590008933184480a4497892e1c347d944978bde3ef2243c4870e1a3ec2243c5ef1f7511ee23d84870df23ba2243c70f1ded11ee77c8f0288f311e423d86f91dcd11ee3878ef488f33be4780446f88de11e437c8ee488f31c3c779446f9df23bfa236c46d08de1be4771446f8e1e3bc2236cef91df910ae215846d0e523aba236c7111d79119624c84650e523ab2232c7111d75116624b84590e523aaa22cc7111d71115624384550e523aa222ac7111d6d114e229847b01c237042374453836e37b21fac3f508f211b42328dbe87eb06dc6f543dd88b21b741ee845507ea114c38945118a2214545e5465d94ce298c32e84b688a329d432f444f83120e7422786cb08a1118631f865308c119ce3398bcc90030c4c0ba82728e473dfc7c086b70e451ffe0da82488e632f4439d8a6d14711cae1cf87310e5502161cf808d01091ff65e986630e3d05861d0852502d605823b8c39f01b202c404246cd873e1b32367c39f0ee21b3235ac3890d9d193e02086b48b0f2f4c5a38b450c9e161a3fdc39f016a0212351c39f0d450da600083710a460da23fcc3a10376060c0b0400980122ee231ec77b0c791fde1cf85c28b5b16b45e74535873e14d21a6c33b06991fd618a84ea8fe7123c6268490891b124c603848c8fe32a1c6438a8e8fdf0c04616830483470e942c7817d040e05c40d147ed83b230740ed47eb92ba00245a48acf177102ee05d812e8b6316c45e740d78746035a2bec57d17a51f9646f8bcc8fbb236c5e647d991ba2f323ebc8d917990eae1d58baa8d4327645e743ad875a1a823eaca3b17a11f4e51b8bd08fa300041b447cf94722f423e6c3a715c11f2e4f18bce8f8f27745e747c58742058228ec3a70a391f0e1cf80848f830e24019457f8afe2f4a3dfc58717a516162c28bd28b07160c5e94617874a068a1d4c3a90c2d0a861508bcc85470a8c5e6429f853e2f321adc00706b50a961528bcc880b10145e747bb875a2ec2206c40d179d100e2018bce8f7300245dc412982522f2a093c12717951eae3e98bca8f530e7c39547658f9a2f2a355c7d5179516663e78bca8b271f445e5446780121aaa22dc5930b322f721f5cbcd11ce1592070c46701c2367c08d8d951b2e36843f18bcb1b0236146b783eb1aaa03e46ab43af9aaa1e4c6ab40e18eca116c6c08d7f075e116c6bf876501c20fac6b88d5908b21b741ee845507ea1c4c2298ceb17e633b21d7cd6b1ade0ebc1f540e19aaa03846ab47a584521e8e19b830a8f432a743c18a868f370f241e7837a8f332f4c3378bd3030e0f5a3b7c0f501e20dea3b6c9290e7e1eca04fc3db013d1dae5e5834500aa049a3b4ce17110a3862296c52d06f51a4600486910d5504b60968bca8dbf0e2438286de8e271c4c67f445b88b63622316c62d20511d9e31690268ecb116c6c543dd87ba))) (q (q (ReplayFast.packedGroup 6 0x261c5e843498cd617c428583490d1e119a5a9c77b0efe0fb25a8c1850f891fd619b87f48b6b16d45998b16969f0dec21a839709112d364948b1e9693075c01f81dc837706ec0df837a968f16d45998b1696830c1c60b830896772f441be8a0d12f219e259cc773107e236a59bc6211ced2cd62888ac3157e2f3c1cd848896572f2c287812d085a02cc02b837a964f2c0428e8bdc96430c640da81d6963f254441e891e873b0e745e94b1d8fa6325c3e74a0d941a283c1be4b1b9796037c0964a4f953a293a58cce69058e39aa255c4a309562f721dec3bd07860dea48ccbcf168a1b1c48c47ef862a1fba58ac1af04911f8e6cb87e31b292c4e5e6866f030e0a7a586c33701ba0c12582ca9d0f022a1a580c413082a2f7257fcabb15212bf624e838f08192be64c383db0cf1026e04d867895ef2a6454342af81260abc13a4aed82ea010c2f181e095d73c6c5e78f3d1e7e2ba620c8f2315c33c147864adf9e723cec20c8f0510092b763eb8c910e41205e07583150d2e1fba005c177102e002c1078e048017114c00547619f7e2bca0bbcdb902ee36ea24dc761179e2d1480343dd87ba1bcc24d493f927e2f42559cfa315663e8256dd04308bd23fe47f8bd095b31e243a687a892ef037419e897695af2f4c2be83d9031623aa56ac0dd03662992569c1b515a317cc2e64acf8f1a1bfc4614ac78ed237ca557cbd307362aae2f9857c955300dc2eb8aa782ea075a552c80d111621e213bc1b314bd099e13b82670ec9013602680350f810f5e1eb8bd28c0318042fa8b16917f081c45f4aa189ee135a54fc39d07362a6e5e789eb12312a5e1be83b314f52a4e2888abf092529ee3c686ff077103b607680eb150d29c61cd8501092529b63c4878d06f9263654c898c94cb015c52f43998fa228bc1cc8bcf14c72d143504a619426296a52fc0370f81078e0f281e30ec9296e5cd8b7294b32e6c33884928fc331e43d847df8fbe1f845ef4a5197a2261c527c73f0cf11bee63d861a8d5b2f2c1c286fb0d5929165e78b450e0e0ecc4624a418bea173251fc1fd03f216124e1cb29138528f64dc89bb0de62ccc0eb47f78e9a1fda51dc501179e2d144b74a39838228de19e85c6946b2ccc4da4a33979e2d1438386a086a326d41a889b294631bcc0d987c0945f0e543e84a2b80761f02513c69b0a65288605480868b3318d431942998b320a6250fc319036a0c0a279c65909e5286e2be8585072202f605e837e942f21f4406843892e713844b94a11831210e24b8c971137527fe20f837e93f7199431940a7814e021a2e7c5cf17b9264e5cb899293ef21f41c24599852209e42cc49f397a605f42c7853293c706243f243f59cd223dc73543d59ee63e1a08dc3d502360fd24f0cf0d1e45277e0d389d893bb151448a420f9c2e083c70c49db9efe12bc7c049d986fe22dc4e8c03d0389197632e88748f9b19743e68bde939f0e241bd49cd97a60f646258584938f02dc09349c591f60e121c0cbd1130e2f0c1c049c3966626524e0c093057a1d7a4dfce17112638624dec6710cc62dca4d7ce3f1c8d0b565e6880d10f20b542f243eb87d62f324d6cbcd101a1f9416a8878935705d413649a58c7e18ca4d0c70507d924764f5891c933b31342c1499b9cd223ec73546679efe199c7c04999933e19e24cbc28f04f21f3a14ac2b5052a1f3a4cac1750abd0b463ec82d10e41264e5a08008852f186c14b867887d720341f54991865e0d04475498f97a619642c583d8931b261c1224989879a0f1c1bd4985847a08fc1bd4983865e0c0a4c0c23104660dea4becbcf0f8e327424f497b8df61f1a4bbc319034e0c0a2fbcb310bed25d670b888b1c3125265e98fd70b2221a47ed8fe9129124fe76689871d9d23ae2c5893e91cb2394475496792ce2f4a4b9c3850daa25fc4b8cc71137125be5e785110a0a1f1c4b6c707179525ae539860685330a643e74969807a0dfa4b3c3970c9125965e5833d024d23ae4758bde92c73ddc7c5496184a608bc43d4087810e1f0a363c1cb035a08bc363495f80b203a24adc12117b925665e784e1070a26243e549498a2a12642d7870d08d2174423e493f8b122f7249cc8e9070924be19b8bca924f0f341e382469247391c72e491d8dde245a48dcb31136924665e786fd168a127a48bcb31122b26d464b89b692272f3c37e8b450f8d244639b87a8921f1cf451f490d97962b2c5e587530e0e1d9246ec6ed136a23741278c790f69241e39987a8920b0bfc615830492071b8c1dc4901979a203447387e4848b26cc12289ba8c132f4425c84b70e7a182247fc4b7070a25fc3ea47ab97961f6c3a487aa91f31d3c3d448f5955a1bc4479c73f126e1eba477c84104910c46188832b060923b65e580f7067a04b2470c92d104d1d8e5e6866f030e1d8a46fcbcb01ee0cdc09348dd849e09143d843618afa12240c480b90ac90d7e1af8361162d209e413891e838b076460f81de8387070c0e284349107138447a888291b71b9c1dc48d983620dea46bc0b9016e1d92465c3350615231635087c706961b1a461c6e907711a8e292852306f5039622180e50d4514b65e682af015e0a82295c52b0a5903a601b80e903521f02460c3970fa122fe0b881dc917b253c5e6453b8a7614e41bd48bb8bc605d445cc1d51852075a45bc20704160dfa459c0f70a0a) (ReplayFast.packedGroup 6 0x2f645e84c97862626041804c91876621c2647c775123d1c267c38f890eae3dac405405d8e1201745e54c8d940e2f42645c31501d60c0262cc0f716722f2a51cc0f7147130f673482c31cd520861808c13060d2076410881d1cd239ac7308e55187a394a3d8ca99140e2a42148c7b105221eba5fec011002e10d41c9850109112f863c3878b07d91fe60b687f88ec32f2c6bf83af02351d0e79789f91e61125e5e584350a0a034c3a1403f8aba07740eb803f0d3511be24b876088b31164237445388a638925aac0e11c4d2ac65588fce88f717bc7c18f9688f311e449f847b1e2d2d3623c8f12969711e478845ef8bde2d52243cf9b090d224607d8c58911b2f443338891111a1c8a58ec5ff17a51de607c8779179517fe2ff8b4b179d1e4e07c879317951e4607c87911795286e50d8bd28a9b15242a68bfc95db0c544c08304959f1dd45a648cb8d320c5407581c111952a2e28085110a1e2a2c5e54a6581fa1e12004cb43001120a64148ace947f0c84576499d81b629920fecbd3168a2f3c1cd85ff0af907e65e981f903fa267451f496f8a0225ba477c83d11dd2bee3478afb02ea194c2ac4a5f80aa297a35ac6ff0d6916763748be08b2f3f8c7f285970b3909de58e8bd081cf039c13b472f91361cbc3a287a8959308fc07d84430ff5264e5648992990f148c21f83970da11c0e3b38702990b1cd43a8853495172a743bb8a8a896312c45e64c7f8f021df41f64add95ba2f32094cbcb025e304c0944c7b96620d4263cc62f07d931de5c58b7298eb2e6c5b948f38de223ca639c6ed137131c63c18c6d929a22b44704c6b9f32121a634c70710e1319e0df80590f8131962ee85890ac1317e38288c498bb28045c5889d14b5316607e837a98af03ac0874b398dfe2ce262ac6ff11b529165e78a3313162912629c88110ed12c619b84b093f70cec4824531848227ea297c52f0a620dea309c61317951b8637083b88c2701543094c4d8a12135a624c0fb0f8530ae07780f306f52fde5e5812d17ee04ba431c8630ec1297e06d81a914bd30966128c2b17b911ae23584770c46083c7024c47953a2a2a305cbcb025a2fe4305427180da01c41384c4396021a023a0ca990e8117ae5e5805b0bd512162428f6a988301e403f8270987f01d403d82709877008400c8bcd066e19ca61cc7b318da1ed24fbc88113ed22a645588a906f930de6cb8d9502861f8c5e54c2d95862a12615cf2f18363cc24e9cf1b13a63c62612cf311e5e108c610c725179d30767978c551e61109e211842717b9306e4f68427179d30665058bd0982b2f3c5618c118e0e1f1a607cbcb15861d92606cac318132a745484bf583be2fd40ee4c07979a1d2c602c8fb0fbb1f6464487dc98072f4c2c7817f139930065e58337025928563be8733113628520aac1af03660dea0a8c8eb02a2055434d4bff820a0dfa5fec69b17e709b403b827297df2f3472987591cba39ca5f6c07d0fe52fae5d288b6975f2b0c5e547858f0a2eba5f4c03d04160782527ca8f190a2a124aecb8b149d00264ae80088cdb0ab433647ef81d61fba43ec87d101a21e250aca150ea21ea24dace691cd61d5447e8bde88b704e409d845b0969173e2e985ce8e4f39e43938e531cb925864da835112c20e125f3cbcf07e231242034be581e61f0257bca0715ed038e1bd80e30f811b9638288290dca0ee25f1c3f513360e122cec59d17b92f8641486de97b7281c5ecca9d150d1ad641486b48d4b2f3433786a497af03bc5ea421d8632076210cc219043a2f725eac0b30f8504365588fcc82130434084826c8e771cec1c24bc997a617d42c24bc78f2e1e541be4bc587b620525e1c39d091918ee0ee8b490c752f0602880ba977f02dc5e542a5854a0dfa5dec9290e7e1eba5dcc5db17712eee00184a906fd2ee602181d6976f060c2be4bb582da09b2152c00307090a865e682a5180a0a825d9c32104d92ec63c18baf95462a1a5d5c33b129a2eac5e64bad80a22f2a5d5c0b705392ea609c835a974f2f3c1f8840d0d022fe4542878f17952e96216806f024d2e8e5c683f301a60dfa5d0cbcf0e4a3ce25cfcbcb025a02ec05580510d352e464dd824506aa0e125c7caad17a12e365e58135015a04b25c4c69901d6287a5c0ce171c32085c10f837e96f7143c3edc0b709111aa63ed86a896f306241ec4b778e0e164a5bac13902762f720b2c16516e305e43e24b6f82160dfa56dcfd710d214542d78fdb1fd2126438685d115b52db62c68b6986f2155a5b0c07b00ea09aa5adc17516b300ec130c1b303ad0976130825d0ab12ace1d2838492932f445c58a508df72f4437d87d28937126c4a448639566218a2f7cab30bdd1d9e0bb87668e1f24fc387446f927e11ba33bc17707ba19dc7444479927e11e2412c93f1049114e0bb845287d305dc1f440e182ee0382236c177127e0f74236445587ba05dc49f84548e5305dc1ee87288cbf05dc1ee865e8d970f7449f81770d9511fe1ee8177127e11fc7a541b787ba05dc0db469d82ee0f7434e486787ba05dc33b8e8288ef05dc1ee847688d705dc1ee846a88c705dc1ee8462823705dc1ee811a8c5b05dc1ee862d1cbd206e005881a9033002c40c45158936145224cc49b09311d863b08866890f2acc243449795663e7c24b4b558ec23f0a558c7611f89261e55887ba8d1f)) (q (ReplayFast.packedGroup 6 0x362e65a8f4e9b0f353471c4c499a9a38da51dccb51ea1242e3d081750b5216f46c38325125a075c49289310b6e1bcc51d81750b5216f4192892d03ae1bcc45a890b07da362c5e94a3b9b1e3124329863f16222dcc5718b0b0aba2f4c2f98569179e363436f8a5b172a33841f68545073e1b3451d8915046202e401d8b4e989316dc2d48c489b1f05d42d485bd064a24b40eb86f3155a07742db85bb0b722c746bd8ae316162c445e9895b0aba15642f98569007e15b43298bcf074605845b986df07da0e7c366852d19e22534469803b154a25826c6c229179931262ac8ae2815302a40448c488a5b1574296803e9b0f2bdc6c388b5107a0fb45e986e71b171b7c2f98bce9b0f16e46c3452d8ada14b2429c04710a6075a6c4c31f041207726c3c83d163e247c5e5894d19622f326c2caad0de61eba2b1c1750c7e158a362c4e112f9138e36284e30a891f0602487c09b071bfc648493991ce24e2019c03b006535f60b587c481eb00ec07a495b82ea18fc2ac47ab953a1e0c57f46ad8f06247a23fcbcb0eea2b2c3d586ac82b715744ad855902b61572236cd4d196a03e423688091ab211fa6bdcaf314822f4a6bcc6211ca535de73a8e3f0e2535d65ed8bd09ae712841bf4d718e0e09ec4624d6f8e0e2d1443a4d6d97a203ac3c88af69ad301141dc472d8e5a11626b3c04302d635962f181d696ef2f2c5618b76817f042c05f837e9ac701f40308bfe9ab735746ad4d61814609d26afc27b19f135765038c769ab7281c5b9865302ea09b26accf19183a3c6a6abcbd3205619c481648199a9a38e440c4d5597961a6c5d284f90a1623aa6a9c4e10cfe2f3c2f983cb073614042064c6f831219c44e647b78f6631bc3db4d51858e0b0c1bf4d4f97a227f454e87ce9a9b38b411b8e2e966f2f3472a8e61166d27c679789f11e61352e5e7870512f9308e2b08c230ab93526336875e8fff1a643ff4d29955a34a26a3c0930ebd35163b78bca91b304347ed44d989b2186a0dcc1b911b1350e401870e9a830cdc61589049a7f1e043724c0b8922302c2494d3d81f22e0461b846a9a770cdc07b89049a7318fc1394463941a2f42153c66d054d0ebe23180f99aaa355c1d780f91795336e7248e5d19b534de54c83b10fe1333e05b8cce9a6b2d2c7934d338da626ea4cac5d7132934c61ae8bde9a5f0dec05a84889a5b127415e8b0088c7118c08d87e31b0134ae5e88a990c3534a637389b88fa70f6c3e94d27862608d41fb4d258d1e1b7263ccb0518f1343e0568d0e84c300dc1304d23895229cc5594d21807a00b40ea4d1f8cde26f42bb8bcc9a3b011402189b89a3702e405b8535179934663828d168fb719bc3ed4d178f02236a5bdc39b0cde2dea68acaef15e21e4c6898a1d0a320ecc38288da8c9f193c1bf4d138f262a8c3c28a9101ee2eba688c4591ce63a1a687c4af0fe518a631886290601343611a86971041342e5368c2c89d70c4c2754d09846a148431f8bf30d36270a683c33716d308a45a0495d80c204a249fc31302ea20045a481dd17e6028c34d8b6906fd1b764ae8bd08bdf2f4439f8d0287bb06140b0417796aa17bc0bb893f07ba1b747cb445996aa1162387cb550e1d11965aa846490472d54411442b96aa10aa236cb5508d911565aa845488ff2d5423f4d05873616c2681cbd1171619e2680c4c7099a1222606c777181933fe3bb8aa3152133f6352823d17992ace559837e827b2f2c06e813d0259022e047808b03b933ee19a82fe81eb03d402a87c0921b03dc3bc890c99f32f3c56188c4997b2a8c3178cbd150d33de5e58cf5816e3002679c511152601cc5ff4283851a0a0c3af4073892601cc2444cf1886a0dec44c88c099df01645184ced955a1bc43d74ceb9796016c4b24ce98eea24a448f41a1834206743838c90810b08ec22480b30109339e0b9858f0abd26be3ab8f6a8e4f39dc3938759135d33965e5805b0261338e4ed866700061a6a670c8ad17322dca377c4e10daa1bbc48a46338c7e198c22082350c652bd65998af515e6156266fc6ff1965314e37e8c5299bb1c1c4a882b899b71884739490d921a25545e54cd98e0a1a8266bca99151d33567978f31022627fa669c1cb03a223fa440c6fd110221d225cc4b917a1334600283849557024c0874765961a2f2a151cbcd066e0a8c048829c8e9f2f4c55585f3012b02543df42ad855a09ca39dc74f0ec912e639d84b8999f0cdc14e4aab95562f4a666c31317e5332e0558c3a99930ac41558bdc998f02ac3054cc595321fc2150cbcd055a05fc1504bf9979e10345fc83f099872294453837c99833cbc33f8f30997f2f3c2fe805b080532f63c083ec997724bc4824cb9816e32de282848896ab3a541928e9281c32d540708c331c1903860708e249867385c70c8c331c0932d67a38f4514162f42659c77f11b509c64aa827099630c4c07b81b50f4932be4f6841f179d32b6016802903bd26de4db8c6f137522f619d830b0b8e08a445e499d89ae13a426e8bdc87170e2c3e8478b837226723c3c7870f160df2655cbcf00b614242014c41841a08245ee4c3f8e6a1ea2138c0f71795035e61f8c4104e2035a652c69903820c2a650cbcb0a0a0fca64fcbd307ae17f41cd8c9d98c215fa64dcdf30e063884711820f1c0a1be264cc0eb06321836306830297b30ec45ec4c199832) (ReplayFast.packedGroup 6 0x156c329864517ba129439a82769c6b15ac2b48e338b1e2dba718c32f061138be0ba855d1692380432a856b16dd38b62f18b589c2306cc0d784351c220552715ce8b08c938a61ee88909c4f08c44c0843511813896255848a9c4315b46114e1f836606bc6974e1d9c022bcc6d38dbf1bfa0fb439a87ce9c3712bc6914d3982ea34e25ffc06317fd38567108c48994f2c5c6534e13937e2f8a703c5e302ea15742b6856b0ab2192c32a8b5b190e2604700831316822d245fa8e0703162dbc06184f702b538461de88c09c1f2bcc6d34e0b9ad637cc31180f912ea1b6a704c1af07b934be21a8d2e9c0f321c21a8e03930216a2700c5730ad2308a6ffc52112b537f605684af091537ee0b48b509bf30e6c21a8a2f1a5d37de30a8e1891371cdc44d4df59e72362a6f8c043043937be049826a9bdb0d1421e472b8f262bda11dc7450e5508e611c823b06f537ae54c87f09bd3011402189b297b31df45ec489b91362b623fac0dd0fe9379e7bf8f81154a12b425282189bcb02cc2444457955a115a455c8ab0fed16962d28fe497ab1dbc5ea4de38c4639226f0caf5162d377e069866c9bbb25446344ddb845220026ecc6230e251d0e7978f310e8627d45ef4dd79aee39cc3118b19170137567bf8f8113b6348a6e9cf0f1e451f7e55682770cf229d44d487df0f69348e53b8d229ba32ab4270838512fe28f26e7cf7302473ce46c58f5e823f047c09181dc883f3cbc20f8f30934b26946c54dcd8816358c2454dcb8dc200145f14dc99c2e38645c083a30ded35de7248d7696b70c4c5ad4d779ca62fbc72e8d769b8f3a1c22c4dc58c46392472e4dc381121f0a5b7c49300e62dba151c0b7054505360a68bdc8ed702dc3b54dc18c962f72158c2290c8a0ac4400439387261f42297c63f02ea178c29785588d3b1a7438747b38bc6256a2d3c0f10166049a2d2c5a50b4e0dfa191c3230f6528de07b8a3688af138422b4d0d862634326dfc175007d2eae19d894d17562f3461a80b7053d36f67b08f730e123d526ddc78f158611b23c3c0ad17ed1afe3c3837d0e020ee2271c6bf09c536e65e38a869b6f037418a87a49b6b1bd4481446d95322a4222ac45508da2024522c4191e091cee5e58bcf148a1c1c565873a9b6713a41d64db1900a2022616c0eb01ba1e4c6168bca9b5f29a413b40ab81560dfa6d6cccf179936965be8b729b4716ac58f4be591562f926d0c94d123d30662208c189b3f2dd409849dd9c0a2772678c237115a0c4c180467381a619ca489c6c712251ebe54e87ae97cb1d4461f49dd836e27725ddc70507712b7e07e8980954b276c1bf8a319efe12a47c049dd8c462b1c07c49a59e362f3c7878f2315bd1eae4fe87aa9217191c54848499efe3e044ed8bbb0ccd1fde39a87f68b6f1bd42db46f79116224c1c2447f9796254423f46e19cd2354473546d5957e2a422dec6f70b6f0fbc370837c8b5305a43e24563844a1ed40ff824310e90896112824b10e9050e0a18a9d140e31e20a1c5b71b3e050c39a8233046233c41c483ec88af245437686d48287368c5e58d9f0b5216dc22b85b90b7a242c55283250c1a2f342828303067a0cec5888b1d02ea08cc1188cf1071221242db85630b72115c2de890b154a0c943068bcd1b3e08cc2d48da70b76368c5e58a07046e08c4678838902ea36842828b73172a2e646d28bcf00ba039c5188143166224f449a89dc909321d442481d7155200940a1c5b70b5216f45e98aad17962b8c6d68535007e269405c8143025d271e28289c6954b242c2b185a90b6e369c22b8d9f1b4616ec2dc8bcb140e08dc5b98b110b7a2c7411985c7045208c451c833b179a33c41c48aa5071201745f280e71b5a3612552c87111a614d243ecaa510fa07726d6c77d07d936ae0bf86169b432c442db85a90b7616f42dc8b1d0466171c1188a39067633c45158da11b53017443a4da782ea32d26d2c5bd0b7216dc2dd85a915a22f4a6d1cd9f0b6e08cc1188a0719e2368c1c4873507d9368e6cf82370b6e08a45e68231046633c43fb838907d93686189817516b600ec44281e09b3f115c48585bd0b720c4c18045358a6a0fb2522cbcf0e0e2b2c13d8a4496772ce459d44f1955a2cea22bc0fd01f616dc22b823119e1115e48585b908ae0cec5e984f099e333c45e944f18be62f3c07b8bcb0e0e16f46cf8161031213c45884d9f81fa03ec2db8cf0934b30e43da86f303ad158e48585b91a4e158c54e8a070ef22a1a2b1c56317a5229645288a71675195e32b85988ac708d42b147c1806a1f022b1c4410b6e16a42dc85630ad226926cec4551011366e32983529b3305ac5904d93907e34626c8c4a504ed363e7bf84a51f0136363c086e70f5d355e02e81289a9b1c0446d4983861e260a386c70511b5174638685d09a7b18d431c8bdc92171e0c4854cb58ca62e1c2ac490b940e242a5aac66f17a511ae6a68d3c81f3353407c846a82ef32d46a680f902ed2b6e6ab8ada8937355c24d4809996a202233bc0f91a9a19da41accb51069180e65a860288ab03e46a684548e5303e46a687288cbf03e46a6865e8d9732d46a680f916aa1b2a0dbc0f9036d1a7607c8d4d0d39219e07c8d4d10cd11de07c8d4d08ed046e07c811a8c473534311462d9a9a03e4316481b9a9a206a005cd4d001638ec72845af9aae16ba2e8cd570ba1)))) (q (q (ReplayFast.packedGroup 6 0xcdc12089049b432a6454744a18942147231bcabf0c6d1b5654e87770da92fc639f827687ab0f542434999934626620edc1dd17e2076a6c5cf3b1b15364625a8bf69ae71a6c4e64331866223aa5b2c8eb16c9359e0aa87a29a0f0c640d78d6699f73c3416a4ccf907a3682648c52d1ce5057e0af815d82ba2f7261dc23f047a2d3a60fc66f073614046fc83c71a5d2cee0d38e2919f5261e0d08b3a92772cb449d8986983b0c640d3864d13b12f666918d808ec31d841d789771ad52e865e78ac3146506864aa81a096cb34f40794ad780fe122a401cd97029236523f5c97f14e634aa2b0c19d17b103ce2b08c1f0ab500ce07980328fbf08641bf46398e7a29dc13b43298bc218e42748329075905364bf89e51371052e6ca814b02991b261be81e7192118ce1d28cd48c3b37b45e5452d8eb23952171c2e30e1d11ae0aa830085c73764401429d9ad637cc7058623000a11aa0b1cd8b183a2e8208fc0eb0491022608f852d05de14b45e9811f0112058c5e6866f0c3a14b458e811f05c62bcc5e98ae30112058c5e6866f035e0b9c0d98435168e308c2b6829d016a055446089891b762f3a30ecbcb05422f345e580b705f206bc17381b31876125a296c089179a08a45e98ae301122f340ba8b1d05c62bcc33783130a5a2ccc58b45b78cde2f3c60184c3979602dc282866f179e0e6c5fe8d2f0ede015c1e68dcd0175117634b863285c720f408f42d59e4637d20b1c5350f2a1e5c1f6411f963a047c2db8bd301122f3416a81af03662bcc5a38b17086a08a43378ae31c4e308c6d3856b0ada32e45e582e3035e06cc21a8bcd0cde2b8c611856b19722f2c2b681211b4e05d46f28e270452058c172845d16722f741f684f70e6a364460542e38c3a2f343378cb917962bbc5788b23165a03ac07d8c5905c622441f6829d11821b2439a80b9098626243668c0b179e2d943f587de8c3b24141958ad709ee387c00a88c1131230345e745b797a6022408f8af3179a08a4189866f163a2b8c0ba852d16662c5a16acbcd045219bc58e8cc505aa2f2c5a38ca70a4e3884667411f81122f3442082d504520c4c5e98d0717962d040c5832b15c616dc180868b02ea047c1ee8839107e2bcc6f28bdd15de0fb41cf861d0af62f3a30ec4f70cde0e6c4c48df9180601342668c0b00e635ca2dbcbcd04520f7407d80fd11221a8c21a84d311810b56662872b179607d619b84ea811302245e98ae302ea38bc16a85fd179e2bcc3008b330aba2bc45778e371c4e2d4c0fa8dd101ee2f2a17ec98106150b56044894d163a38bc5788aef1c6e2f4c571817515e60bf44568aad16a6348c48f8633179624c449285050b6e06bc0d98435162e37845a38b230ca615747008b730ad638d440c8b4f0b3e296465c800301721cc453782d50c3a1bea2dbc089163a38bc5788aef1c6e25346918bcb0a0a2f4c571817515e62d4c1898aad162e378459986530aba38046df887d0ad60e8c6fe8e1d0df6065c2db861c9c732ccc58b4e37978e2bda717c83d0111389e0ba85e10c9615626f2c6450b16156a0fac5fd179e1804599817516a60c4c6e88bcb0a0a37940d281a903ea30a40fb843503aa04c40188e349bcb05d45a481dd1b1207ac0f78d549ba3353462a4d9f80aa10d256dcd770c4239ca17ecbd301122b6c5718b1d107a2c5c59982fb02ea2bcc2ae856d0ad6380417e8af302ea348c18982eb05ea2f2c6df81d70b5214140398ba5004a10d264dcd9f17952b6e57b87950f2e0fb2407c6f303bd14d654c8a8681132f4c0448ae315e632f40d781b3086a05d44208b1d168e15747008d230ad62f2c28288190912055405c88c113122f3c6c983ed0e6a14d20d0c80f034120662828de48af72b0c53687b08af33dfc7c08201894a12b45ee4089955a389c5e787251e322f4c5798089062638bc180823515c605d408f8cbd046615e478285911f9240642e38201031618347298e7f1be60fa40708d87103230345e58d8115de14144c1811b19361be46c983ed189215ec30887351a36393440e8e6108561c9c4128e8b106211945a58f271e7a28ec41a8adb02ea2e2c12c855b0ab215ac2c585e1091638dc5ee4adb9c7e391c72e8adb08ae37445998a9f1c392b6e7b58fef12ea0fd43118e730e263a1c40184590e1e3c34402871110123ce46c58f651b7a3ddc426887f08de121c56d4e37894a1f3a713caad17a6022465e8af3062638bc1808233046226247138ae30b8e05d41c485010736047c0c58aef1a460fb42bd8bcb0e6a346c4c180571c3a04bc24585e1023a26445ee86450ab535960218d649c5f1cac07b8bcb1a4508061008e0482a7054c0a84e11879a2b52703cb331845348e59c8c5595de15dc3fb83ec8af3384470340898112133465e408995c62f4c5798163163a32f460b868b098e1344460808917a6230457183130af22c745998b1715de20fc1d985770fed15e6717884102aa2bc4577839f14da31541f64089979602240ba831317a60e240d98e2d0f8238bc5998aef07da15dc71a855b0ca626f454c87350c22346c3f987cf0912343c691839b037a115c5e740899c4e15e442081af05ca05542da8bd70166380432a8089092d2b6e0868ada8af715a468f86530ab515e60ba831317a62c7408f8e2f06122ccc1978b17107e0fb41cf837b0b5215e42bd856d0926) (q (ReplayFast.packedGroup 6 0x2d2c6eb4121963a07a40a18121166620f458b451b8efe37da0f7c7530fb104860908bd315c637fa090c121140e2c740f48bcd115a022452d865315de05d457a877b1c3d048609085f517a507ae4c08ca483d3149c189812117a617d42fe8bcf03d2069c5e68b1716662ca40ba895b1b122d240f581ef0a361a2c60b8af315e215746aa8773141a315228dca071532146a293c12117a617d40f4852715c638e46ff452782422f4c2fa85fd179e07a40d38bcd140e2c5c29380891666369c55d8a610f621e4c67849d98036006400e89d895d73cf441a41e982422f3457585b9140e2f4c04485fd179e38840f48c8507d91c3e38787291641146e2dc8bd3011217f428d8bce95d72bac5028a0907652c863ac8d4295d7050c09081a717a602242fe8bcf157636842368a3703d22f2c3c483ec92b70c4c4ad4adb878e0e4a550cbcf1e321c946d8495b82ea07724abc99b121b2c646c34823979e2f2c3c787071a591f4638286df134e1f1a3dcc4dd11d517fe2eb8175164115b637c811b0a532ce46c0439987320dea138c33b04e22412090ca0702422f4a25cc90d097113565e78f1b08320b52090c529179a17fc72f812116663214732412195c60484290895a8937253441e8e56890b2af45ce89570f710e9e1e3882282432f342948cbd1cbe13542948bcd1cbe17fc6428e6516662bcc5e6852915c6397c62e81751bca389c2ff8e671cfe394c6f983e901c238fc7258e611c0a383454c86371b02046c37c8c490e4e38ac7238e5d15b6371c5a6800b103a11e465e8bcb01ee321418990191f923fbc3ab8da7184629847aa81210b1a08dc67883ed060a06bc4208d930f02062c1978991162e236c5e78f1b08da143c0a58c25074e2c8c596805d1e4e2af441889b515d6180c67988450ada309478d8bcf1eaa2f2c07b8b7509ba04a424d84dd090a11f44c48aa089373ddc7c5846f093604342438f871ee63d7c5468df51a863c8c3898f0d0c463c146e487eb164d15b66b58149151a3d7c7bc8f8b08de126c08684871f0e204422a8a47121a372226aca9909aa133426384d115c617fc1898c850c6e39945e58b3315e6308c707856b0ada29843e8823707da2c241c48d931a2e017463182e507f62e9434d4c6382ea00fc0b0886790ce0dea486c97f0df514a665e8e5f179a14a42f98c63179e243434c81b519e2175c6d38a609ccf22b45cd8b7315e6194c6d381750bae20f46f04e65962e20fc1f64aa786422a9a72fc1430111396e1898981104125b64b68c0e9cb32f2c6c081489b672f8c00186e08bdf2ab42f744718c9636ca22fc47108bd395e49486ac9ca31e3c6f64e4f815a04ba294cae30a52175c4ad4e4589ba2a824e8caa51bce27420ffc1ff1371052e0a58d968a5b1cb429684589c7b1c1c13d4daf8e0a32ca39ec73d1b5d1f7e14b8b910c3512a625487de8c3f1e3c30f4dbd9f0e121a6b0c33516d1357e6de84869a5b2f3c5e589511586357a693c0df189932060da8c9898272d347934bef9f12121a319c633198129a65e6880d11ce2fba487ca69121d2ebe5e784e112b21bf44be45e5990217922d4c1b10b5119066b081d4800f001c5ef41499ca62f3471f8e051be635ac1d786f902910a766cb86411b29052614e871302912a3678d8bcf1e1e34b47918f05083237d2183c1b51a4e304c183415d8f2630ac5d78a8c822b04540ae447d9796036471e446988d211f2721c7350cf10896112838497df1794640890091132fbc6e34887910e22245ef4df7955a1b9c5de43f5873e05520a4cd4307ea2c646fb8d971b2a1b6c0a480050dc1384e08d86f89baf3c9c226cf3d19e5112e225844d112211aa56dcadb1bae39cc31180051c2533ee67d8f5e8fbf12bc25287de9c833c14696410b82160e342454e3d816604ba71dce3f1c8e1c2c56d4e379ef23e2a10dce1704363862696c7111bea362c3928f1b10091c3e71f865f1a8635e43874c7d953234ac63e87d497cb34b415d8b008ef71dec5f24e2f80ae388e24e84f49bf714843d94df79be6350c387899b1b0f37dc70b4d4d8ca634aa66fc1af19bd28ee70b86f71c31208e2258a2e8b7b1dfc0cb85bc8ac3065c2b047738ee635323fcc52504621fe223cc82308f110ae2158478904b208c41245af88562092238c5af08e111a62d78468906b28ec41a4d7794763d92679ca3b1ec5114e2298d8681c303846c344659d1a1192624ce23189119c63388bd28b6f16dc5e94c5f98be2f3a649cabf19e5229664988a48c7318e45e84cdf845637ea3f5c7eb17a1169e2d38bca90a7281c60645e78bce214a669c1d319a51176290845c99b320ec66f4cb199b22f3a520c6991961232e28f81ab0bae290244dc22911951a0e504889a86531a0c194408581b20212299c53317a519de33b8d769b7b36f45e840bf80fe02fa019c1b3006538a61208d669c432a6457f4e1f87de2c5a70ecbcb16ea2c6a5e0cbcb026e2f02481c6f512051dc604687709b870c844d54387870e1f4207ac3c301e9219e0528dc2835306a40d2837a8e1f219c38740f5835203d22d2c5a51fc5336e4a68897123d3246739872c8cef324466d44598cee116238ec241066e1c72705c65301e52da61898b689bf31df43c0837c860f0c4c11a83069bdb2afc2364dd1845234ea4d5c63f13553736311870a9b7f1c4c6e486229b77) (ReplayFast.packedGroup 6 0x126a1b4c7dd179903661da8368810f036404345e5979a17943f247c986761f223b9c3cd12bd1dc647d8772845b08b43b84539970a24ea1d3c539074d1dee501877a965730445e74ac9803a00645c04a9f8046007c5c04a1d8cde122a483ca1d120d1dae3b58bca94bb1a3c04443f997a619bc32642ff9bbe0aa203cc07907962f3c17f83f915861e3c3d88bd08ff733643fd43f980f2134c5e583d307a2261426883f9036a01e21fcc3130f450bfe03c83d307a226142688a5d00f20f2c5d0877700f20f2c5e78bd30cde134c26883d307a2131426581b5073a2b0c38389851ca20bfc19d83f91cdd297669d8bca91af31f45e840bd8abe02f40ee471b8e362dca145c3910f7d01e6145807915e22f4c39d8bcf1586364c3fdc51919fd1cee1e383cd130a0f1c4c4815507b91b7e598882b162d0fe646b8a5d09110a2e268828b179608a469d428b95e620f403c84c50996134c5e9866f05160f1c601839b13121b7c1d08185163a0fe44e68b1716662cc45778bc702d61cec4a8863716de149c66c85aa8e772f2c05b88de8dbf26241e688130d462f4a145c83d17a62b8c5e78b4515de2bc458b8bc70516284c55d8aa315210a2e5998bc7179e2d14337828b073a2a7c1c88ba117960cdc5e580b70fe619bc744812d024e123c02e8bd106fe127c5038e1b0ca2267c6a64527923e0c940aa8b488517122465c80b917962544737407989960e7c39d883d17a619bc293873b09962f4c33780b5098a134c1cd80791d16122203cc4cb098a134c41e8af315c62f4c1cd8bd30cde02d403c878f166a1ec45e84079816a39b43378c0300f22c741fc8b17017601f434d837f01fe381a03ccc03002a004c4fc857d00f201f43fd828b1655149e5e78b4515de2bc41f68527178e1b7c38289a7093e30546a5839d19722f2a39dc0b5098a134426584d315e61cec00a800d130a1344009839d1d1a2e846a08bca8e772f4c33784890e762b2431b8bcb00a2237a564cac9016a0e7c26284cb1d1a2f4c3378e6d091201e45098c0313f20fe45e888df1bda1e341f6473b802a00344c2872d120a2cec5778af117960cec536873a9d1b0e6c5e94e8b816a18dc5e58337194100be206802f08053a265e580b719413a1e32a89f88e1305cc13944878e12121a742c49d17f72f3c2058bfb08191eee49e87ba9d071a3c4d94e818096077a640c68f01e5264e5e987bf184e160a4a9c69919011aae4a9899282a72f2c35483850e921aaa05ecb49017905461e58bce829f05440a9814f0d3539f6163875e8eff2f2c284805b174917163bf88db0dce17125d9c51f0d320f2c5d946c5979e2d143624df19be22f3a659c3ef1965394619b898505fd37c63828b450a7d07ae18a81ea86b727f47284333866604fc1ad4cbf95860442614c32102ea2a9c61481d4989f2f3c2fe805b189e32fa2edc5db1be12a16288850115090a9e1538bcc86d30e541b446d195e61b4273dcaf3012910ce5e785010865025604a857c93f32f4c4fc837e8e9f2f4c1cd874e813b0dfc1bc809c9cf32c645c04bc997a60dfc34d8bc89993106c6644a93940e1e82254c4ad09511e2e3cd878a8dbb03fc0678a92814b2f4450386dc810f02940434e4f979604d47274e7381661f0a113c94312a61c52111c2270445136638a84d89ce30c7c13940d7864219b406b816f0cb5313e62784049b33175c6cc448f80fa01bc2474e639c8e2cdc731872691870df453688c29cdf1c1c6074e6d8cde1252733c4350fb536ae34d837f0cda36aa72fcb331662077271dcbcf0736140465f80b3131133ae2808677873601ca1d5c645075518b61d787671c1a3854724862d0cee1162639c3970fb5228645087a894eb2f2c28480f719d5001e537820114ea001a32fc9eb18e514b632f852c8f0f2f2c09a8786988302344ff450b8a1613e46204e398a3e1a6c4ca4d7991e2220a550cf0515410ea621283a88f9302e43e4812698730c940ba81d68c6f2a8c5098636853f023c051829e95530c845544be58d161a4c5ee472d866e261448242c58e360b120a2cbcb0d3623ac0278333028a10b2311c31504522c3222cc3af0ece383470a86f90c4638ec71f865f08b235e43964bb38bae2b4a56dc0190036007438b41c183820f2c3c18af693f31a6c1c787be8f5b2ab437887ac91c314040298059086a2dba0e0c1c1140e1e822fcc1730b1e156a0e0c5f917a6147c2eb81c08d0f1cd467645d393ea27e2238c95111c10c9e2e98687064e11c24ffc1751765101e21489fe81a3101c0688402882310fc56d438d88220e32421c6031085107e39a8c38882f104420b841e951b19b42108cc88f171e2c1bd441f85822f921c6c38d0819044e6fa8a8d083e044c3708d4282cb0594710c38f06fd035e33680d706fd15562aa85530cb5323e4968c8e9c1f0d145e64c75915a31d26ffc38907d907060e086990b9937de029840698ef228c63b43ab858209aa162c3ab17bd0b0616282c106fd375e09d851c93f327e45ef4bc982fa2f226aac17d0409035e04980d69aa3318c1bf4cd1819e03542074cc7979604d46634ca5994a2f4a655c0cf01aa1012652c17d0b1e2732631c0cf01aa2fe25f3c053082e2f9a5cec6f1166226ca590c50109ad27b602d8509195627b42074a618a0a2e8a3ecce7308c91dce47b8cd11aa1149e5778e1e83d3))) (q (q (ReplayFast.packedGroup 6 0x1f2e5e68bcb016e0cdc1518ba2817704042ac404997960dfc25a8049017519ae5e785450c8e1f2a233c66b08cd331e0108019062a19b404982290ebd24865e580dd066e331a44bcbcb01ba2f02407c78f1025135644b8921101d0e2e28f83d106da0e2a0b1c4d502c637d2728c2370452296c5e6441d979e10742064867886a219a6fbcbcb015a123c5fb4ded979602dc287860b00fa28726c5cdf51b1635644024ddf89ce349a674c3710ab120de41b8ce89b972f44500894892db2f2c3c4874d12d936e618981af02d232b2297c01506e214ba3fbc8b10fed197e556865e85fb0cf417e476181c2114c3b387611c092f5600a801317a936de5e9817f0b1e0f621eec98507ba0dea629c69919151f863f087b4910322046448c5293af2c7402e89d7086136be5788aef1b7136965e58505025923de47b82b3179936167bf8a6f1f0135ee5008c76895702b425581330916050432c8bdc9af33c6c5e7882d106229145a5437986f20dfa6bac41d199110c65e78501086135b60d38a369acb2f4c5e783950a4600bc4418daa8e5b34bc39641ef973607ba6a6c1ab0bae35ea0f5c33d03d534b61bd839f07d933d65e886c30f9e1a3c6d34ced834e0f1266ecb951b4928e634c8a38955704d45554cd9907e29ea665c0ff01122f42651ca0717a12cde702876916fd1e867318e2a8e4f2cdc3938e611b6e394a16cc699140e1e82169c2d905a621da235c31308d517a62f485f117b9323e28f865498f701e45ed4c5b954618ba623c68f18b502660b7809904e50766014802d03b127764ee8712981324944988bde92bb2574207493b96de1efa37bc1d3039e1bda441cbd3071e16344c9482f8a22293a416c82d105e356479346f9875e1be2312c9e913ce24ec31288828aa3152c2a881da97d704d4056813297432f3c5d08b45069630525dec9fd181107b60f68bea819f033c07f849296ff383470a441f953a1df420f42a385462f3245cc8c7119221c20b3c52502cd209e4a68826842f22e40ea82171add14c6290853096e306d407b8cf114822f323dcc4e90f71129e2538e6c95fb2f2c2828cf4919b21d4466887694331bc463d4969968a2c5a0f1c19b1796255454b8abf03c525165a28ca691f3398473b48f5805e2dba44ac8031b950b565e78f190e4a0b52447ce171c32223c44a8bde901f250448f47bd8a020e32354c6a9070d1ede5038c468f231a945a7459b9242166a3b6ca090fed026604c80a303b90e1e49483868e73332c5e646dd80a2101235acbcf093a17f46fb8afc8d4f2a246518a868bab05d45a442ad82e60ab207ec08f03c103ee5e783b71d09011e2ea80fd008e03ec3518bd28c3f20cc64745d58f222bdc5e8454d82ea359228dcb7f17262dca269cbcf0e0e34b2238c10113850e1e39c87b6808f011c26987911ae9011e0238bd082cf059c5b842f9943223e2179c5d502861732174c411179d0b5e1b683868117361467681d6808f1ad45e58047116a1db2023c7911ada2a74503872b1522133c07d80fd0d6a2f2c353861f179e2a2c238817505f20bcc17482d715c6146c0ba85e311ea075c5a4837b008e35f45de808b17a61ac449f837f0ca626f4675451b8a362f4c5d9839b16a215345e98a07004216343de8bd30b1a281c59986dd128a2f4a36ec0f30d1e1b7436c866f18aa2f323dec03f0abe25a436e454d97a60e6c5038175153a1aec45587bd166615344a2880e8f7b075c3798af115de2a5a3b6ccd907d9146e28d83ed0eda1ef461f4b51995a13d40318e8092d3194c4de49458ca6154c4de80890f7d203e5f9827301e60dfc34780a3101e26ca35ac0f70e5518f631e83ec88e311c45e580f70e5511c617c82f30f222f6c07e80fb08e21ad463685ab179a00041bd859517a5187e5038a9d0c3d1a9e54e8abf1521166e4a284368b2b05b45a8445b88b616542cd8b74844b33741124593979625443c7896c84f720ec1be424f84f6164c1278384843b0c843538969043916160bf85849a8b19bc5a74d4189ce043a641c64d06fd23d61b8839289bf198c26f43078d2a0c1a140c7e505021c8240bc1830a651eb64c08c8a8f5323d449b873f19061eb2231c235102d0eb61ed84630f510c7618e83ac9a5f06cc64c4cff958633fa682c33b129a0c0a145c28b06fd333e5f98e38809f013c098469187a6297a289c5130d210bf618982fc92f72f3c4f5897a99730e746824a2797a6147c5134cb397a619942908c0295fb2bf41bf424982aa0922200c31513020c221fec40107fa049a0f1c75303c531f63118c2f0fe912561cd850f09291dae288876a98b71bcc1f389b898730044007805d0e0e35145154333857a0cca618c66f1a5d204e56187b0868b0d1402d820488672f4c1cd881282a305442194c11979a008400c82290d750abe1148315055d28761cd8a1c97cf339c62285f8970b22b46674a3d8c42266c5e6492f8c7e08d4400452d80ba1c1c497812688a7114c70b80e107d237cc6188e1889b313645e841eb81d607aa22cc52d08b112e65e88aad09711b564fe86d492e325c451e46bf92e228f2316c3ef0d7d11de23b862c8227044c5e7444b98b6112a59dc9fd1bd916f60cd85bc959f228c567495f832e32ca49dc36f1af123ee4968c38871b0e345e7483b907636ba3eecbe7179d1cf639e8bd08bdf17bc5e8449b912e) (ReplayFast.packedGroup 6 0x1f863f487e099b720f466d4ce589362f323fecbd30a421ff202fcbcb16a62bc45e988a317a22e2c39f8a9300be011c42a84f1141a0e7c36689bd0172339402a87f9169d058e7878f2302c53a3e0fb89f306fd397e31f8ce69c972f3c2fe87a08b37228c2cd486d914621b4494883d0d59390e73588f71cd1008e0118021145933060d681bd198139060e881d31981385600c801b145908be392844c83ff08bc0ff47119e0a39043888d769c1b30dc3194ddf978e1ec2501c737140609da6e6cdcd18a1362e34781c51cbe37a255ccd8b1ebd1aa67068ab881e307443544067979614244c480f100cd37066fa8d7680cf019c0934d998f06335a59ec83316622c5a4f8cdf5134a27c459e4d9198262ba23b1cf0d0ec5358e6f18dcc99f72f4c3378e4a828f0e94516414597961a6c0a38144967b1b6c38747639b8e1d8a592cb3d164a2c5a527c5110a0a293a1c3c7e7070d33ce6888cfa99df2f3c1cd850f189d339605c89648f6f011c73f405f8a2214143db403180be00a40188bcb016e04a266bca131511017e66b805f005a2f2c05b812899af077c0ea85d7168a210466acb33162d33261bd81b91551081634d820489e738143cc81b709e503f60b780fc98cf2f3472a862105c5035606a855a95d311345748cf298a31884688460993fa1822624c1631c8130e6288850519ad30d62668b7a909b3c3c78d89a51e463d7c6bb8f79109a11bc7c58f8d18671d5c06dcf6b1ee501265e580db009130be5e985f5144d2efe2888ac315762efc0694c2b9cde38fc7314c219e1a30e2600c05d19912fa60d58be8966f2f2c19e8ce4962711745e949c7938e2f2a57fcbcb0a0a364256fc0451b312a265518afe94b73c3c3884a358e26376461b8d86854f0c24617830481572f3405582a68cef198c33b4a2d99aa30824f6caeb0cd220d2455cbd30b1e22aa4aec3af166e37ca455c17f0afd1e667028dde8ec7113467986699ab23c8a1f8c3f118a210122edcbcb0a122f022eac3130ba9159e5e580b707e5153e5e5805708790c2e0da8313061513ee5e88a0f1c8502be5e9839b0be613ec28f85db015e1a6c2b38bb30a9d159e5e5850f00a202dc4ae454f89f62f4c28f839b015e17cc2ed869b0eee153c551802f0a222a2227dcbd3073617cc28f84330bb602bc34d83c907961e6c05a84fb0eee2bdc5e844fb9796143c19b8c2b07e512ae028840e815f02bc5d98bd2815f2f4405789fd153a31e2057cbd1015e2f4c2558bcb0a1e287403e8c010f262f6a279cde3158e1c0a255cbd1140e3312241c5110a022a3a240cbcf082613ec20644458c8a3702027cbcb026e013a1ebcb4115be171a102c51f1845055e2eb88fa818f2f3405b8763186a2c4a01acbd3006a17f457989f307ae327c02d8035067a143c07b84810266120c3348af30bfa10fc22181bb073608142c18157018e017c34d84ab0d16171a1ebc5fd0736110c02d850f030613cc4c4840e806b00d45e88445088610fc57983d70f3212045e68a7518aa0e243fc837a806b110c0c1898900b610fc0c1876f086a06fc5158183086a10fc3b78c67006a0cf41c48445030e2f3457188ad02fa0e6c5e8805b0a1e159c4de8af307da320c4558ba489e7060c21a843f0ede26246338035067a0e242208445030e2f342fe839b00b6143c57189ed030610d40df833d087e1dbc222805b13120e6c2878653146e1a4c3458567093a10542098417015a04cc6b1813f17ca23ac27949ed95e60fb457788b11a3e27e452d80ad0916358c099456797a2194c63385fd13da2ab46778c47137228d46198a2d1446159c67a4c33955a33bc51a81750aad0ebe1d78e15189230cc37c46518ca20272746cdb706fd3a2e6a18b811bb139de6e68d11113e39d63108e509aaf2f2c6bf87e3036d2ae61078e14952b2ae454a8a909773069c6b047bd979e0edc3de45db97a617cc4c940978bb6025c5dc4cc980b621c2546cd5710e1109654684250cd92a366648a8c8877016c21d4c3f8efa30fa728ce531bb131162af8c450ab539365e68e550c4239743ec4e4b9cee2f4a724ca071b4113c62788bd089a72f2c3c784d28237046c70a8c491866384a6efce811c1a312459b8df31c251d8640d876099e73cfc6794d779e7e35da41acf3f10692d3679e8d76905b2d344164dc7969a3ca25a5cb4b105930e65a58f2888cb39d4232489f9cea371a229c4531c95219e2298e4c8017114c00540e181c2392a41bc0e11c991c2e070800a81f303e4385471381f21c4a381c0f91c910ebe1d787028ecf0ebc3b3411b82361c0a403c1cf100d11de3b78866875b065c1d643dd913e20da0f8c15507b907b60f881ec87870f0c61c445988ee11620aec89102b92f5611a8e5089632f3405b84b096e30edc6ef45958d322dc2115c22b0b29144e1a085128b7b06642de4809834a20224afc44317a91fde50787f68a5f004429748558336257a269c4d31795201e4fb880710a9379e28c8cfe8f432f3c1db84308ec320743d046238ec239fc6f38e4d085638ac3118e6e8f431e842154e8595e62b8c3584e8182361d9a73bc187193d39be5e68e530eb223e26f3c00b1c9a207210acde7042608542bc4e6194ee18ca404c18302c12016404870f10091a9e55187830d4d2e8e2eb81b90b9908e600a800d0472310205dc0bb017918765e5805b0c39)) (q (ReplayFast.packedGroup 6 0x179c3be873510a21eba50bcdf302921be42cb822f1e1e3c8c6248f5f13422a842f18b59190e396a1f3cabb190a13941f643bf80762f3c5e888531b022f2c73f85f702922a840bb8c8702aa0e7c6c983ec82ef2a745038c78807700ec5e9415d9b0205dc5e5403b97a22f3c4298313036a2f445e5815d17962f445e7803b07cd05765e6822903ea2574410403b8a3e2a745038b4500761a642b08b0507d900ee0ba85d7062606d4410823304620efc179837102ba325c682803b145638b40f0805d1056285a57fcb59130224fa50bc88510e90f9e5e58bd1179e0f9c50b4a35836e344444ac7e91129285e5038cbc87cf05d42eb8313036a147c34c80f7104234141198231121a22640eb85cd07ce050a346cfc90d19280e5e5833701ee3a220bbc47b02ee200c6ea49a19fae3f244088a2117de3dac3ab868c930b34fc64283ec87cf1a3c3798aad07ce26cc58544b9896e12e24b9cc8703e125763bc8c1717b50ef643f8d5f0779247673f8e3f1cee165c07c8e171c320ac4110814a921b34fc556891d07da18444864957990a364c1f6490d9056285c4b947139ad61c4c6ec47fb95861fea45cc7d9163222e222cce3f1ad60fe47238e5d08b2073c0e88a3d1219116671f83f91c8e397470286f91b0e28d422c490d8db63a5222cc459112a324245cc7d908ca266c6c38dd890d72f343108e551c7e35ac6338d430e2725d43898a3503a21b6a380ce3f1c0a324448684588d9721ac36540f98b2e1c046e68ac701f11dfe5e78d7117950ad615a83688ed72d1445888b913410fde18983f68e0331442cb468d908a11bc6de8ab08c932dac65e45979ca639745e68d1112ae39da1fcc76712b90cd65cd83f8830f2f4c7eb859715fd02160c38cfb0109061e3248bcf17a2281c616868d17962fac0428649030e0c640d38af3066a013c5e9866f06121a6c4b389850ed63922324c085030e069c6b043f994022dca0dfc03718ad02161fc8bd3010a2f345e88c5d0efe327c0be8af315de2bc432687010d0629b41f68e0d14060e245e98c9f02fa2bcc3268701073619240c185fd086a23840398c1d037e1ba454c83f11c96101c48d477f810a2f345e8889d0ce23572342cbcb067a1dfa0d1c1a317a50fe65e78b3b17a2281c54c8af315de2bc4616857b197a2f345e98b8b113a26f432681a70632276434283f9183a22dc09081711b15320e6c98de697d7293c3c34b3b979e2cec4158c5b1a320fb259dcbcf16762f4c2fb869911952ef63228be496772f3c59d8af1197a146441f8d189677134459d45c38b862ce41f6468d940e1a320dfcaef15e206fc1f64b3b97a2061c4bb8bcb1d262f3a558cfd717a63f242c88a628a7f2f3c565853e918725ec6c8450780ba35a2233c5070d26119a380cbcb01ba12d459b468d95de2bc468544699fde11a2342cbcb0a0a1e1a29dce131d263602277c77d177913963c08bbc80132e5c004416382c60b52231cf0d19ca21fc55843f997962e2c4f98bd307f214145e68787113a26f464143c594da2cea1dec46f15fd0d162e8845e810b061c0428bd1140e118c6624343867a2faa0fbc0dd078907ce7f78498837f0d0c38088c28377139c1de84d6810b061c5e5833d01ba021418a84e4810b2f2c0f98085037e1a143468bd30cc614ec0dd41f3830e2f2c19e80dd09dd06ee5e98bcb067a03740dd839712ce0d140f981f70af92e4e5c98d7a8ca3178c32845db9796037c2ed418780be18dc7018bd300be061c3534e03979e366402f4d55916e35541bf471b8a821c6a61fc8451c6e11bc61f4aff90d22bfa365c5150d952fbe423880b08de2fbc531486f9ee63304091446990de11a26c8cf5f19a935d678c8bcf0e4a20c266ac8471ee6218c40f8c3f90d231ac57fc51511b21b2e22f8fe90d952ac64318c6b14c721a446c84698a2a3fa423486cb893217420bbc6cb1f1205da23dcf8708f521ae558886a821b04344354a219ef23e32423cf77108d207e7bb8f8c8e171c2c40f481b9036207a40ec70b1039002e005881c8a2b406428a45d1a0321742501c77717b5003e0078e0291b71e0446d480783a6201a1d6c19d0759241e5018bd091e31df448344258bae33521bbcd7508490dbe1bb836f13ea23c4315867e9413298c5e743dd92a20f720f1c1970332078a381ca09187d03e638180f884571494115497b9b2208ba381c3af0e052566510837a87f32f2c05b83f915fd068e33d81a28fc3180c42242d59e0a0b5229fc97b12b1116e5e78acb0a7d0d1622d8130830f17f40d380471796142474b8187068a07b43f04e97979a24a466d8b528fc32bcc44143a98bba0ea2376c6ed0fc13a563898c909d27281c6064e918c221382707c68f0ab52fae287805b17d510ee059843a8ddf2cc437741e99e0a2f3c78c872503d11bbe54c86ee85ab3c3416a42e39ca60b8a063ce0f018d397e1cd8c3081e31dd40e780f090ff3dac43f4e0d8a2214040884d779afe1a7243fc87f0cd23dda672cf6b108e3ddc7aa87628cd32d343348d7693e336c470a8dd48c3b1adc6c2861c8fd3365c3f48d94911b394c5e689a51bea27c438781cf1c19170641e85c08c3b221c446409d8c7e397c04e422f9e322f3c609822e80bf017c6728047159e187257fcbcb01be2bfa436c6a312cd017e02f8bcf10a62f4202fc86d00bd205e5e98525102d) (ReplayFast.packedGroup 6 0x8d426f425d8f0638146b58df30df20c8c01d8bcd17a60e6c33786bb134a21ac6bf850f016e1f6c6468bd10a6a2ff4267844304b91aee5e9859100760e6c7eb8e55179a35ac3b38e3f01c20fe43b083231cc638ac6bc8f1b1826168c3c18e051be61be40ba8f6b1fde3f2418982ad1f26140422e832517a23d54782897b1ebe3c346728f7310fe1a3423784b39efe3e044ed8e610bcd0ab6114831317a616447eb8c1302ea3dac7f78fc90c3e2fcc1568a2d169a1aec11483130b2205d47b58fc90bc638b449f8f55035e3d7c66a84b30a611aee7828463183214c230fcbd30b223f5c7e4863f1eaa230a2f3ca6317de36f46d885bd9c7e276c518844f1d15165e71f83f91c8e38146f986f90b2d092e089824b1be9168e57589ed08322b82292c6031ea911fe4a8861f116a2ce41f644658fee0fb212ec22904b911566d880231c2a39046e486e108aa365c6ca8c370fce18ca19fcbcb01ee280c19b854f17a619bc0a48ded0a4a06146b9432395e2320c5e8803b17a62bbc68a8b45153a05dc503845d08b20c8c69f882b164a0fb42bb89690efa107c66e8b2f15220d7448589d5158216fc4a38874864700ec68a8bd302ee117422c8363140e2a745e58aef168a05d4189832310822c241d988211a0a1df43088a9113962754117891508ae1bcc40681df0dee21ca191c03b17a605dc22e8a07153a2bbc5a289691a322c8c59683ed0aee1df439a8cdd1522242c4ea894710ea0cfc191422f8bc608ba1b1ca07153a2d1441e878312d22a444ea894d115a2e1443a8cdd124a24c41b1864688b32f2c287839b179a08a433787db066e02dc221854f0f210b9e71f8d811ca638146b58df30df20aa45e583f91c8e39745e68c9105ce266c3f48700889f390c61e8848864b321c71681f1002630c2173ce3f1be638146b586f90e260fe47238e5d19222c6422c42a99bb22b1c38942a19c7e35ac1fc8e471ca6397470285e684f738fc6b583f91c8e39743b380e11cc61f64232889513b909761898d6682c70a840b1424b804639046df4243876208ea0eec7d91cea11920e5cd811cee03e46cb8d95186e1f9c6c341638e7228b2045c1631ebd00ee5e7803b0116072c41e8b450dfa253412e831310ea224c0ba842503ba06d42d141cb979e00ec04581cb037a20f45a28aef15e22f4c1258bcf0076022c2de8b5317a20fb439a883d168a09ec5e7803b011616f45a98bd107da1cd45e98bcd107a2d14121427b955a158a125cbcb08fe25446ee844f1231090e37e866f1756062443b824b04862ab43da408b95c600ec41e8bcf168a208c5e8803b01162f3c15487f704f50aa65e78bd10076022c1548a9317a614145a98c6d107a2d142128175115a253448f832515e2011c2d1805d0e0a0fb450687350d9a08ec05c812705c20b9c43e88fb070a1bcc54e8353029a194c49f45a3807620f45e78b45129a21d45e88a9317a611745a988ad123e24c44928b1706c609ec5078cdd0476191c462427b95e22bbc13d42a9907a2d145a98c6d084a05d4456894d123e0c945e98af115262c2c0da887d0e1a0fb4506873504760e1422b8c8715fe2a746cd408b81162f2c5e7885317a1022e5e6803b107a2f3c5a28bd115260aa441d83ed15e62d4c5e98b17141e1cd45918b2d0b4620f41898bcf168a10945e68a9312a205d455680f71212337c04581b30292089c67a45a384522f3433780f7179a141405b85a31b5919ce5e682290cde280c15186b88b4706241dfc52d10e10aa65e6803b17a22904549425d968a20ac440415397960e140a987490ef227ec2d1422f846208cc6438b5b06f500ee5718bd1179e214c01d415d979605d41898b45045207d419b8841036606bc212876b02922e6c2308af310022fcc2af82ab050e1a6c47584f907e505265e58337045219bc2828cf7140602dc21a848f01a619b4154817f092d00ee6c08bcb179e2f4412e803b1fde3f246b587671c7e03841fc8e7f0ec2398c7158d751eaa180c78c8e471c0a05dc34b868b0d2613342638bd30b2219cc2fb8df30df22474609822f0d76394c0a48f0f1e4631247af83bf108220fc4868f0515421c944ab8ce510223dac43f846f10162c241f68d5f1fae184446c84570d9606f4721897502b90efe7aa8f5f179e2f4401d825d062605d40bb85f70b221a4c3458697168a3fbc7e48d6b0ece38fc07083f91cfe1d846ba8603084a3f5c1f38f6b10fe211c7b9846f10d2145422f85d109323fa446c8d5f1b7a0efc10a81dc921b05dc54e8a0702ea0c4c2f18b5917ea2bcc1f383ed073e1cd468d8c8706f633d43f9898102ce12a235dc95d02ee1334263867317962f4c0fa8d9312ae0fb463983f48ce72f2c5e9817506262f342fb8031179a0cdc114866f016e1aec3398bbf09de13941f6485190962c5a2f3ca350b2d09765e78b4517a2281c54e885317962f4c18981770bce08d468689ab0a4224bc42085b504ba2d7c57c45e780762f445e78853179605dc6e88bcd01ee05d41898bd30b2236047f78d6b0ece38fc07083f91cfe1d847318e2b1aea3d543018f191c8e38142f3803b17a22f3c4298bcb02ee37445e985911b023fbc6b587671c7e03841fc8e7f0ec2398c7158d751eaa180c78c8e471c0a17dc6f981490df2165c1178f0f1e4631247af83bf1341179e6828a171a7e20ac48683ed12d2))))) (q (q (q (ReplayFast.packedGroup 6 0x22b43bd846107da200442a8b39050e017446f41b798da2d4a0c2ce051ad637cc37c82a8828f38fc6b58df5022639044ee86db186e051a04ec06514262f3404e82290c6e2f2c6e883370f0a241204ecbd300ca027401d40ab979a0cdc114801f00421ce461380aa813b2f441898bcd0452011c3d5878318f6284c545866f073605d431b86a708da2f2c5018a4714aa1ce405b83370ce61a6c5778cfd0a9e027421a8af31cda03fc2ad409d8ca6192c23082770b560f6c42a827500ba13d421885fb06ed01965e8809d0ed22f4c0328e3f1ad60fe47238e05140e06146388e7f1cee03e465e8dd117b20a820c2c03b1c7e35ac1fc8e47179a39543108e5d1a2239fc3db878315ee11fc22c40f99ad6355a04ecbd11c7e35ac1fc8e4700ca38146f986f9140e03e471f8d6b07f2391c01d832300ca2f4c7028df30df202743c18b8500762bdc223845d09be0cfc17340f99cfe165c0e587e301f235fc6e88cc482c708cc4c086a319d102761cd8bcd1caa18843378e5d192234446ec82a91cfe1edc70b8ac9153e35fc3c183130452143c64684b1016e0cdc3d2873917a219b450e86a5036631ec5ff8ccb1cce2e9a032cbd1140e32f4503809d1a4601944158f5516622c5c5a18b3f163a2bcc04e8bd308ba0c8c78d8d6b0ece38fc07083f91cc631c473f8e2b12f6281c01d8a8b153a1d846bc8c130b463dac7f78e05179636040b184330b6d058e729829d1ebe06141898175140e2a2c1cd83b7190e0e34019816313020ab45f941859e0a3c341258f23030a06da14ec6f11fae211c2c8839b1e363f246b58f7314421a342378f7f1f02276c35b8a3114ee18cc0b18f051366179c51181b70f760a720c2cdf51b2e365461b87e70c65058e1db8adb0e2e103434d817307c60f7c2ae409d97a2281c65e8bcd00760c8c0328bd317a2281c545866f073620ac03c8b310de22bcc58b8c030b0e07f458e89d7030a00bc2188d1709862dbc1f68777086a133c39a80270a861eba032cbd302c600ec6b587671c7e03841fc809d1cfe1d841918e631c5635e478d8c130b4638146f986f917a23d54503897b197a2f445038e7f1fde11741ab8a0715160e6c18981750bc638b4643822f076e0ab449f826d035e0554448843500ca2c8424483e507c2380420643579e0a092c72982291a762f2c59c8c5484973c6c7868f231ed6211c5e88fc91c7e0d5c2de896308de092c22443579e1a3d545e88f1b1ed63f244d2884d10fe1122156c3b7140e19143258357107e345c3738a7b18b201745e5890508160d04156435798aa0fb45e5839f01ee11aa156c32f16010976032848882c700ec6b587671c7e03841fc809d1cfe1d841918e631c5635e478d8c130b4638146f986f917a62f341148f1b18262f447aa8a0712f6058c5e88a0715163d545e6839b045239541898e7f02ea37cc78d8f6b1fde3f2469d845d064a35fc782886b1e1a2694426887f0891058e3c28cc5197502766b587671c7e038440e83f91cc6391c01d83231c0a37cc37c809d088e2f4c3c18b8512622494456894d107a3c6c7b58fef17a23d545038af708ba137c66e8d81067e394c72e88b908f235e44bd860304ba3d546b587671c7e03841fc8e63103a38146f986f9013a391c01d83230f062f4457b8447170a2f4c22e84df067e394c72e88b908f235e43018f1b12f636045e587b1140e2a8c1cd8931124a0c4c0ba8f6b1fde08bc56d82ad13b6058c3288af2855b258c3468f731ebe269415685e3115a2f4466e81751be638fc7028d6b0ca62dcc6708e850b3e0a74370873106ae1a743038a3a855b2fcc3288af284bb3c147868f2304ba22b466e8bd307363dac7f7865302c633844b187431b9e1a3212ec25d088e22b44a6883d1b0a1c8c2cf8b4315e62c5c4d68ce3138509764b1868d1ee63d7c4d28df50046385472087430dc237245cc8b430d3a26b436d41639b0a22b44a6883d0ca626f45b98ce115e6167c30e8b3f10f220346718b78813b0c8c78d803b0f0602741898bd3179a38fc6b583f91c8e1d9c0708e631c9a207423c8d79045214942598f051e1a3c8c223866f0c4239543db8df31ed63fbc7028bd11eaa2bdc4bd845908ba1f8c0b18b390f061ec450386b708c6368c577416392c61a347b98f5f134a37d40118e4102c637246bb409d8f060c8c12e8bd3013a111c156863f0d750ab64d28783170a24c44928313115a3c6c01d82ad09663c147868f231bea3cbc79880231c2a27d4336859f1bb62f443298a0716e50ab672c84df17a10276191825d17a60c4c456894d007635ac3b38e3f01c20fe43b08e631c5635e478d8c130b4638146f986f91ed63fbc7e4809d0f0622b478d82ad1f260cfc5e8876d16720fb204ece53013a3e4c22e852717a611743c18b851262249401d88ad129a20f47b58fef08322d345e88f55153a281c7af8cdd1ee628843468f811b0a111c2cf8c0916e62d0c5128563135a199a293cf051e1a3394334887f08de112226fc8ad0f06281c3d88cdd08c512ce0ba8bd107362bdc706832488c71e0c5628a95181111265e985911fae3f245e88f551ebe3dcc259868c888f20f45918b3f162d02765e985911fae304c3c18f6b1fde3f2430f84630b2220f40ba8f6b1fde3f2420c85e3169a3d547af8cd5046a148426f844708922fcc293809c88c73c1423186bb9832) (q (ReplayFast.packedGroup 6 0x281c6c9836315e62bbc1f685770e6a1df468d87b11a0212444e58659137a194c04f884105ca0bb42da83f304e602fc2af409f97960fb439a8d1b15e61334349868b182e143c1898175013e0b7c11781270d7e015c34784111301027e5e683ed0c220e7c579831302ea09b4139830917e60cbc486809f0d7e028434782cd0bf22bd416588f708ad02667aa82ad1fae2f4401d8bcd1b022f2c729827b030a0b9c6b587671c7e03841fc8e63103a11e44168f1b1826168c032809d182e1a5c018850f17a60e6c7b58df31fde16447e48e0509a2026417d82e51cfe0fec72c8f0f134a213443f8f5f10d23dcc28a845f0ba212647f488d91b7a357c4ed8a31089e37545c08cc10fd2367204ccbd3055a0614018803b073602745e88af315de02ac04c806509a2047450386530a92154c09084310f7e017468f883f1a2d047650384cd179a36045e58e5304f60b9c6b587671c7e03841fc8e63103a11e44168f1b1826168c7b58f5512f6211c3298fd7155a1a4c3458697062605d47f785911f92256c0eb821512c611bc434851508be174424c8fe911b236f47b98f5f134a396473f8783107a111c456894d0d5a338423689bd19ba24c44928bdf19d60d64623803e81570ab47eb803b179a36045e58e5304f606141738d6b0ece38fc07083f91cc6207423c882d1e36304c2d18065013a1a5c0188f6b1be63fbc5e985911f920bd41178e7f1e0a39646728f0d028e0cfc1de409997a200ec5e5818500ca0274018850f17a60e6c189817517e609cc5798aad182e2f2c26884cd0132210417283fb0d36157c0798b47163a19ec6a8409982ea09b41ed8bf315e62d4404c869b0ca22ccc079868f131a1b0c36c8e1b07da346c3f9409982ea2fcc5a880990d360dfc2af8557019e15cc631409d97a2281c65e403180ca0614189817517962f4c01d81b7182e1a2c3498509039a08a419b811d168a00c45e88aad14022bcc055809d02b902ae055869b051210942af8c230ca61a3c57c84fb1a920fb4441836d07120b441fe411d9796073419b8229007606dc0328693182e0ab45e9828515e60a1c266866f15fa02dc50184b10546304424a89f9055604742f6815e850f08a418981751bb62fcc345869306ee142426884cd09ea014402b866d0d36220c16b89c3163a0a1c0f84289908220f40fa4287873e3992142c03b17a62f2c0db8065039a2f445008337182e1a5c5cd82850ca6118463a88b1118e23245798aef16d20ecc66f81b306450a165e583370452142418981751bb62fcc1448285050e0fcc336869b071e0f64579432397960cdc3378afd016e280c21e8435092a300403e869b0b0d0b4605881f0839b2f345e883e717a228045568bcd173600ec5e581b70a12019460b831302ea0b4473f883d05d60bd43bd88ad129a2d4c23083ed04da09cc42a83db180e240c02e88ff039a049a168cf1b179a36045e58e5304f606141738f5512f600ec6b587671c7e03841fc8e63103a11e44168c130b460ab403281b70d2e2f447eb87570a1237cc7f78bd30b223f2472c89a5109a3d7c4348e370a2a117c2688c850ba212647f488d91b7a204419f8f0515de0fb41d98d1700ba1e8427a83df0241073605c82d0836f284c65e418580762f445e9818505620c5c032868b182e2f2c19b822915fa280c33780b70a9e0d5c05b866f066e05d40db8af316d2337c0e481cd086a125403e8dab0d360c8a1abc4b10ce633f41558435092a04743ae888315e50c8e07f8c22830b01941568bd1062e1a5c5e9803b179a20ac5988aef062e134458b8a07167e2d0c4eb8d1707da15dc3be8185083e33742368935127a34c218bca0719790ab6032869917a2072a154c7810e8d0a76038860a8397281c2b08b0507d9051e7868146830b1df434341479e363c8c0a3406597a2019401d818517962f4c5d9877717b5061603285d717a200ec5e9851f030a06d41898ad310420f3c1e48980830b281c28f85d70f061d0456941138a120e6c7334077862e2c02032c06500ee18dc5e5407780ca284c65e807708ba2f4a04ec77b10760fb203bcbd100ee20ac04e8065190a0fb468b805d0712284c65e80f70dbe2c74579803b0a1e1bc46388985153a2f4c0ba8313030a0c4c0ba80f7076e178c27a829d07be104c1828e27022506165ce891b0d1e389c1cd841107e2396c4c08423039a0c14089c9910ab901de5e88e3f1ad61d9c07083f91cc6391c0e58e531cba02747028df30df222e440e847900ca18dc173882d1b0206145e985911fde00ec4ab8f1b1826168c089803b1c7e35ac3b380e107f2398c72381cb1ca6397404e8e051be61be445c881d08f2019431b82e7105a255c78d8c130b461d5c5e985911fde3f247aa897b1fae0c8c032809d12ae2f4c0ba8a130bc600ec019829d0a1e0c4c1db807715b620840d7839b190e10d4156847711661a6c15443239f261a9c61f8e7f1ebe39644d241139e0a3c347918113142622b43c18b85088e3374191846c822739fc72c81130e220cfc7b089a11ea90cfe70284548647249449884da85530f942ab407797a205d450985e300660a741898b9b115a0d8c5798d5b08c22b6c328807710010a862268ae9004638543708d10853b2f5432981628497260423541cb80ca092c032809d039600ea125c6371795072e2878bd1142632f41148b9b1ba2) (ReplayFast.packedGroup 6 0x3f247b58f1b036e21fc23788690a2a117c2e884991fd223646af8df315e62f3444e8bd3171626f439f850f0736394c6b589490f9e04846fe8e7b13f228b45648803100907b659c81ec83f72bc464141ef979a2f2c59c8bd103db22743b683ec834b2a8c49b86f1034a0fb20dbcf1b1e4606da0e6cb4517a21cfc5c581cc83a30c4c30641c9852223741c241ad839219220a9c1ad03a2054a0ebcbcd0e9623a41b441cd97a22ab43fb8986839311745e941b79bea39046b5888d1bea008c6e441ab835e112a0d4cd6b07f213cc6f18d971b2a30dc3f38d86834b1ccc2ba414193e236f2093c8f7138903ee05c87d681eb12e45e840a182ea18fc5f980a10f65031e18981751c5a321c117843501520dea059cbcb0a0a06ac6cf8ba480ab2bbc5e5838900aa0fb42bb896501721c0a03bce1505823092020c16d04621f12018c0770062214c5e8403195e603ec3c18175006200fc07d812717a6178c35881b7190e2f2c063850501ea073402080b3034a06a421a876f067a169c0e48e8e816700fc01880fb024e2f4c5e580c70bc6073407a8c87115a2f4c5e5814101650736456892d104d06de03b8d9901f5049e07d8a9317a103ee5e5803f00620cf45e98313034e03ec07a8b41190e260207dcbd1039501f60f78bcc807f01dc01f885317a100fe03b807d01f62f44093803117a62f2c06388ad152600fc0db814115e507265e580ad17da2fda0a0c1a712b608340ba8d890baa0c4c5e58505039219145f281cd015a050447641cd8ca622fc1bf864d137a32320e4c175039216342af41b780ee01f407d8b330b8100fe57981cd036e2f440188bd3179601f407d8077024e2a4c2828aad008e069c4ad803f004207b201fc1a712b60c4c3298175007e22dc347836d09f637fc05941cd836e2f440188bd300fa03ec03b8127152605d42af858d03932f2c28281750626069c05e80ad16c223b20dbc07d01f601dc59985c083572f2c2828df700e60e5c3b74127955a1bc449688330c7a2cf459885c481f701f45e882d900622f4c5e88bcb00fa2a4c0d588cb07a20f4c059407d97a200c45e5833d17a601dc07d81b701ee14146b686930d1613346c98af307da1cd468d8da5024e1fcc10181fb00fa051429941b782ee2f4207dc07717a200c45e98bcb018e2aec64284e507d903be2ee85590abe04042d0837e816703dc17e409f84120c7c1994077979e027c0db83b700622f4c2fe87f901660e6c643850100b210d43ee848117f626041bd841501de1a4c3458417015203ec34d817d02e6185c03b8211177903be5e787f9190e01641cd83b70a022fec448843507c22c8203bcbcf0a020e6c3fc8059086a321c4c0837b015203ec0b983b717f6105c077807704de196412e40b3836e00c45e98bd10ff21b5405941b7813e2f440188bd3140e33bc6628bca80ef0c3403b40d18d360dfc65580f2813f00c45e7809f00a62f445e985fd01a20e6c1f884290096018c0db815d8de2245a068c0d102ba2f42068c03117a61fe40598bcb00622f3c04f805317a62f442fe839b0a1e1014030872b166d027e01881a7013d02ce5e78bcb1c7629d204fc031179e07240e68bd3016603445e88b39013d034667d8bcc81672f3c02387f90bfa2f2c53a868500b6142419e8d5501a202cc4c441cd806207245e881cd17722f3459c8464839b00c45e781c917a61fe45e58e3b14e907265e88a07055215841f641b782ea061e18981a703bd01665e785fd00b20f342184185979e2f2c02d8c4f174a38820afc2ab1ce105763bb8af682931a3c3ef41479ee63854091411d9cd239ac3aa8be311fa0ffa020c041062622ea07cc31319d90286050837881df2f3c1db8bfb01f6105c38440a182e61d6c622409d97960cf4077843a813314046438e5e80cb0fb43c08bda807705d4667403180622f44429803b17a600c404c809d01f21404337839b17a22ab459c8065036606bc618852317fa307c05c868f02920fb2032c06517a60ab40188099007603e41cd80a1062605d404e8501064a3c1460b868b0d262f445568f551be60ac434b82291fde16447e4811d028e1dd4175866f0cea13442668a0715222d4460586b91926332c34041479fae35ac3b38e3f01c20fe4731881d104a391c7268d790c063c6c69a8e551cba3dac70286f90c4239fc0fa8b691a2235fc1958f0d028e21ac612887f1ebe21346d88f731016357c0c388d91b1e11ec365414984be1b3a08ecb390fee0fb2089cb1d193a07f207cc637006102ae2bf8c610af90286032803b17a60ab40188099013a188459c85911f9238fc6b583f91c8e1d9c0708e631c0a1da428b847f10562cc478d8e7f1fae1d847158d7917a205d415886370736140405087f707d9028672a8e5d1a22304c29280a105ca06cc0d781c9182230c41e38d65163a2c5a050cf6b1cfe3c6c349868b182e1a5c7f781f516d203e41958c67184a3c3c4d2866910fe211c23788690a2a117c2e884991fd223646af8db109a21ddc58b8f050f622c74621409f8fee0fb204ec77715ee2f4204ccbcd00622ce45e887f707d900c65e98065007600c404c8c8d013a0bdc0d981af029232f204ecbcb17a20cdc115809d182e153c089409d95ee1cac3c184ea81332f4455682ad01322d14032809d182e1a5c5e68bcb007600c42878bd3073606141898175099a))) (q (q (ReplayFast.packedGroup 6 0x6940188b8b113a26f45798011179e0edc28285e300622e2c39f8a9d1a4a195404487bd02c21f3a0d2ca0717a1060e5718bd100622bbc5788a9d1bf223ca0b0c39b1bfa1274255837e81ef060c0a580f70a0a2b8c01880110bc62f4c6438bd117161cfc1898175045e2d6c74281a503520e7c0aa846b06f6058431d8a9d099a343c3e741a995de0fb41d9870511b506965038bd08307034c2fb417d910a23320a5cbcb17a21fdc59c83ec8133178c1178b5b1c1202620a2c1550611050e5e68337016e19bc07b850503ea08a40d984b10f22098c4af412d8a0a2f3405b833719fa399a078c39b0a0230c2069cbd103962f445e980f1153a281c4a480d281e32b8c01840d380220f0434c851f036a0bca02fc01f00362f4c0be8c2e807f364c62d83ec804b14dc0c182310b51004601f8011004a017c1148bcc80bf24a43c18cda806b1a3c7054011804a08d40128229002200fc01a8bcf00be2f32008c01104520092008cbd10022009417882df179a2f4c01a8bcf02ee00fc5c5873f155a009411b8a0703f6364c26384cd15e226f45e58aef07da37e411d8d1b0cf2369465080d312fe123c3768ab280232f440088035179e2aec6c984ef07d900460128229004a08dc01f8035179e2f44078812d17962f4c5718fc90e4a3c6473f8f051ad61d9c2fb8df3075e20dc40e85af106230ac7158d3515d62f343ac8e53062e14146c08fef1ed62e2c39f8aad04b2094412b8231046635b470286f90352222478682d519ca21fc2378a071b260fb455889bd15e61df411d8d1b1abe19e45a78aa10d1e25fc00881b31a86389c6f28c6514760f5c3948341029504b601a8bcf10a62f42078c03f004a2f4418b8b8b0e7e03c411e823f025a2f4401a8853179d04b65e58a0717a6141405b8899155a19e46a2868f0022050c28f8ba281e300d45e780f1004a08dc01f8bd1179a14e45c58aad140e364c5b98b1119ba2bc45778b0b07da2e646fc891104762a4446988cf08ae2adc4438438820b02dc6a240f1834e00d45e78bd1062e214c51b8bca813b2f3c6c98cd70efa0fb2033c70507d9017e5098a1507da1e045444035806a009401f849b04522f3201ac025045200fc5e68025006a2f4411a8c5c806b2f4c01282350069011e3cd8046809b0554026403597a200d418b40558c3a1c8c4a38878806b00d402a8bcb1766360473f8f051ca635ac3b3803f179a1d6438585af07f220dc6158e2b169638147f78539004a08dc5e88aad15c606945038d5d1be62bbc5788cdd17321be46fc81a90f6222247868dc713da33940db8b451b26275455b83ed085e08ec46788d310e221cc584888708ad00d602a8bcb01ee009411b803f17a22f342808b8b0736069c2fe809d067a016c01a8685166e017c3458693028a205c033840f00c23554668810514b22dcc5078af307da28bc4e7405f80aa2f2c0d38a3680ab00fc5e881ed1799011e2eb851f15a500fe0188ae2804b06b402a803f025a011c24d802517623232023c783154614e4451892914262a4455e8ab5088e20f435689430e35009602f8acf179614145e9883d179a02dc3378047179e20ec2fb8b4516a60fb42128e0901ee0cdc57e84b11b5a237c296839f169e03c403d818910ee06cc01286150fd9011e567804708b104b60188ae2807f015401f8a9317a100fe02a8ae3007e126c02a8ae3007e1a640238bcd015e2f3c0968bcb066e0c2a096c3dd0ff503c60788387025902ce6548b7280ab01540188ae280ef008c03b405580aa02cc5e78cd70f021df41f640b3839202cc0d6805514262a8c5e98e090c6e2a1c5488bcb1a76133426881d707da229c4788a531aba2f420ebcaa30c6e2f2c5098a870a120e24373883f0772017446f80b106f61a8c6e58a2e83931df43c083ec816701540598bcf19ae01545e68a150f020fb2059c0b300aa07245e68b9b113a28545098aa30a7232f457783ed0a1e2a4407b83b30dce2af455a83b91b6a01740eb8a6911ce080a0ebc1d7179a0e141a88b2303dd080e3e4836883df23940e8ca5706d1072602a8bcd142a1e041f640b380aa18dc5e5405580aa2f4c33781c901662f2c05b8337179e34546c98b45120a2bc41f6851918b6293c5018da5099a3404069852d091e0e7424f837f074a3a4415141c981662f3c3bb881317a102ce0598bd300aa072461a8d3a839301545518bcb16722f4439f88a50a022f4c337839b1c12281c1f6839f11e202e46a28d0114ca06cc0e840b3991a32f202ac05501662f3c5e88a070396344c34c83f6816701545e98bb317a2072a02acbd1035a2f340e48bcf03f62f2c6c98af10a32293c1f687331a36184462d87251cfe3c147298d6b0ece1d6438585af034a37cc1d788371cde38ac5a58f191a6a2bac6c08af31a2a2f4c2c88fd715c63f247f7889d1ed62a8c5c58679137a1a3c4bf8121147607bc5e58af317a6202419e805513e602cc24b41ef9c0a1be40d488891e1a0b54672887f08de21a428a845f0ba212647f488d91abe2a843878c3710061b6c34d83a5051507260f78bcd035a2f4c1018bd0834b2a8c49b86f110562cc450c81a5100e1e040e44203873614e444e8aa30e7e281c5c58d5d137a32f410180f7073e346c5fe8d0108d5080e1f686e70f0236343da846d12660d742cf8b23167e39920dbcf051e1a37cc5e985911fae) (ReplayFast.packedGroup 6 0x22741f687371a061a3c5c5835304ee2bcc5718b730ce221041138bd318ba0bf418c80eb1a0a18341818341130623bc12882591c4e099217ccdc50c2228ea132cc650401094644e850517861fcc54d80b9127210bc2b28a8110ca282202ac05519120d72095ce050256384a0e6c799025707346c04067979e2d1418c82fd01d6109417c86df02ea0984033843f08862604124406785fa089c0a98bd118ba22745e98b8b140e26f41a38bcf010a2d1417c8b17165a2c8c0958d5d17323374282826515022adc1288bd1171602140cb87050772019c4d889a9066509461f6842f0e6e02e446982770fe6094421c435d80aa187440688750dfa199a132cbd11532281c5c58bcf168a244c548835d07da096c132835313320fac65c833507090d765e88a99140e32c462f839d06690d1e28283191a5e2c3405b8c3a85f32b8c5e98af3044e0bf407581b50ffe287c4c1834105f21ee41ae42f985fa254c0da812b179e2d145e88153084a22745778af315e2357417c84cb0b9a37e45e88a99140e2e2c44e82fd010a0d1c1f6842f0e5e1cdc4698d0306a610e434789f702410d7612c8994868f0e2438283b90b3a2b7c21a42f9844e06d417e88b307a20f4c72d412b82a62f4444e8d5d17322e2c5e98c5d140e26f466e822705fa2f3c5a2831901d60cec4a38d05143e06bc0d98b17086a2c8c59687190cd604ac3238bc30f8e29bc38282770e6e0fb2133cbcf14fe2a0c3e8851880cf2d1403382b8844f2f3c0a98bcb044e255456187071466099c67f8bca844f054c5e78bcb010a2d145618b2b13ca089a133c34704ce0eca14ccbcb17a22f3c5038ac30531089e5e78bcb0e0e25545a289130d79054e5e68229179a0c6417e80eb02a60d7411382fd01d62f3c04288ef179a2d146ee818905f22f3c1138085168a0bf407588ef09a50d765e587a30a0a06bc0d9843516aa1f2a17cc3370b022f4a113c2fd01d602144778bcd063234ec182833b17a22e2c5e88bcb179e2b0c503829882a70bf4075808511de2f3418c815317962c343d18337036a2f445c58a0117261cf4113822b00ba271a115cbcf168a0ae4362422797a22e2c5e785c1165a2c8c3558b451286089c2a289071a960fb20a9c2fd01d602144778bcd179e2d1418c8707159608ac15c8baf08b625f44c5815311460d743d181b50b822bc45f089a70c1e0be43164153810a2f3c5a2870705fa03ac477822b05722b2c5d78d3b02a50d765e78acb010a2d143c1877e85332f3c3838b45053233e20e7c89d101a239c0e787650bc90d5e6018af2868b3f5c5e98fc90b222364234433f97a6163c2c241cf973622743a981ce866b2f445c5889d11d218e44cb8a5906d10cce5e88a99140e205414b87a70bb10a665e58707041a29f414c432597a62f2c2878897016e248450e866f18061a6c173837f05ee332a191c8430ec6218c4b1832285e70bcc0de8146864731ac18fcbd31fae1644086431780ca2a74317430f8d1e0a5a16ac2d517a1051e7b58f5517a2258c40f81471ba90c3633782e686172f2c19b850f096a2e7a17ecbd102ed0bde36f8af30b0d0bce7aa876313c23d545e88963103e21bc33342eb8d36320205dc5d702ea02ec4ca42e7980627e20ecc1d9025108365e58ac31c79073e0e981cf037a255410642d997a617cc38f42d595321822168c5f307362fe201ac7d5006a09da166c41b1bad0b165e580dd166d0b0606e8793197e2f2a15dce3718662882156c8eb0f7d0aae5038dea85230aec03b428b9bf21d1a143c3950f15090e454824306f9002e229800a850b219c00542038406219a13dcd6304e109ce4a384d884e33144728889e835706ac314426f846a333209fc69b11d604fc5cf426d9caa2f34310870a84c7258c4318c6b0219097e52d8ab884af048420241d783ae26bc0f7410d91b2043412b425d80ba236a045cf190115095e0fa81f3068909464438450847b2f3c2f68415081908ae19d89511209072639281c884231c9409141e383c60fb2106c939070a2034471411382262f4a054c443046602a2104c5fb0672119a007c017035e003a101c7991d021aa20f9cfe903e507ee7878dc683eb3fbc28a41ef906a211a0f6c603108d075e41a8844839337d47b041b78ca62c0c70741ad929a09c20d4c23d1c1100265668008834b0fc45e7418386e60dba0b0c1551cb5052e5a18484814b0c3c71840318ac22c143574011802200c45714033876625a2008cae300662f4c0088dfb0d1e02920a1c92916a6336a096ce171c32086c3604033806600c45714099948629242d84033806602645e88d7b16a62f445c5873f14022a746a78a43152103de38a8541058900ce0198bd10ac20192019c03300622b8a069cb8b113a0cd2019cbd1013228045788033179e2bbc07b403397a2026462e8bcd17a600440698033025a0e7c4b9412d87da00445e9809901a62f4462e8bcd15de0edc5788b8b0e7e37e42728d4f1486357411b8e091a7613340eb40f7953a2aec6fc8a9081a72f4404c86d5179502665e8817715c600c404c8acf179605d45e980d3179a00442f183371d0a19ca04cc0d317a6004407b8bcf07360264019812c8133004407b8bcf01a62f345718bd300622f445e587a9013103de5e98ae301a600c40a18bd110a62f2a069cae30062126c07b80d317a62f44571814b0306)) (q (ReplayFast.packedGroup 6 0x3ac5e681a90cde00240438841107a030c5e88af101322f3a061cbcb15fa0cdc05b8505029e0c2411f8b4f15e600dc03781c5053e12d204cc57b15dd021e0048bd3179a19bc17e80070d322f3c5a285f701d62bcc212808717a22f3c5788aef0af5021e5e58a0315fa0cdc05b8505026a1a6c037837f02e20a8c14f82ed03b501be5e9866f0722122c665899280130bf4003869717a22e2c5778009107e0ecc661873716e6293413b4009979e2f4417e80070d2e02145c58bcd0d322d140758b1700122f2c05b85050a5a25f44d1899f00de186c39b8a4b148e37c41f6406f979e2d1458b82771332352c043809916e500265968b2317162f3c5a2870700122b2c4be84e30b5a279c4cf890f0a7e08ac169894b01ed01b6257848b00de01b40874083962e020c4258c8910ed02c64688152814f178c0ba80c70d62085c3274087914e0fb2041c82b10a221d2033cb331662098200bc96b17a1001e00b8007107a228c72b4007800e0bf4033801712a225345e6833b04820ca45e58e1106321c740d784bf0a12176c49080eb17a632cc33282090a4227e41bf86570bda38740588e290e760b5a00bc017046a001a00bc083002e0bf40758319060a0cec003806717a62f442208501073614843318677171629c42448a070c721fac05c83eb070a000c34d8b7916ce2b72041c2fd01d60c64182811f0366001c033831106721104075807901062c8200bc2fd01d60c64182833b002e2f444fe8bcd17161cf40e78086802f0bf407580071b762f445e58016810713741948bd3010614c43dc86351a7a1d7410c83a8810f0bf40758007063206ac0538b8b00ce284c042814b17a62bbc57883c51796384416a80f105fa03ac00383190356019c0538b8b15c62f4c5798aef15e20f145e582d500062a640428927078e23bc0d68249073e021c1f6869b0dc61bd40618189139a1864079868f027a2632078cc4d09ba050c12383a70d1e263446b8b0916462cb4533827301e1050e17e80eb000e0c640d58067014e2e2c5098ae317a62bcc5778af1078a2f2c16a8003010a052c19488ef060a06b41a0832f132203c41d380f316ca092430c85ed0bba021c74340f195321a3c4c688d703fe2c8c5968b070cb9030e4388b0712c1029e03382fd16e22f2c34181e281071374194824101d62f4c33285210f7216643ae82e70f7e029c1ca81f0802f284c55f846d0f1a1e241f6400781e2001c5e68142800f001c5e880f1179a3174042889d05fa019c280831901d6281c6ae8af30ce22f4c1cd8bb303fa005c0d78b1502d6020c1818d0504a6044c2be89cd07d61b7c05c8d07018507f60338bd101e22f3444e8bd3073635743388af3140e0bf40fe8bcb1c2231745c5843510320dec4c483930e7e0dd2061c0c3091507f60038bd101e22f3462e889d05fa019c28080eb010a25545e9890107d60e6c33880b90e9a2ff4244844304920fb45798389107e1bfc21a82b9010607f2061c3a50112332c2a5855107022d2444580c304460e0a078c2fd00ce14045e9839b0352096413282fd00ce03c40578bd3035209644a8883d17a6228c5e88b8b140e1e3c2cd8d5d088e10dc57987b1152a0d9c4958bdf06ca09dc46b87370d1e0fb41c48c1e84cb2f2c7088e6684b32f440788d7b15e229545778dde81e30bf40338bd104b2094469780eb063218340d78435140e2a6403c8bd301e2148c4a4839284b30c645e58229161909465e88aef15e20f12113c98f04a62f7209ecb070d8e26e2003cc8d027a2f3424d8251027a2f3444e806705fa03ac5e88a991aba2f4c579867117660e6c0038b150106044c2be86df12920222003c2fd00ce04f41288bcd113a2f446ae8af117a609945e58e1107362e643388af30a0203ac21a822714b233ac12c8819000626241bd869b164210443df84e90d1e26342fd85ed11ae2c8c596800684cb2bbc5e88bcd0d062a5c37383ec84b32f4454c8b8b179a0cd452c87eb0709094e5e985ed0b1214ca128c13d179a31745e8413d97a2281c129813d00ce2f4c0d48bd115de2bcc0578af118ee228c41e8b8b05fa111c1288325178e0e242cd846d163e2a541f6836712561cdc5ef836504ed094e5e88a0705fa04f464c81af1a5e019c128c4350a022f445c5807917a60e6c33780f100e6124c29187eb0c7236dc16b82a4827b284c5e88b8b05aa2bc4577813d178e20f463b846d1206290c48383ec827b2f445c582d500062f4c03382fd01d6284c5788aef078a248434d8bcb066e14245d98a990632021464c8841161a1cb411b83950a46146c6ae866f139a264c6378b97051a2c7446f813d162e01746008b23165a21dc16e825309b61f32113c2fd09ce03ac03383b71641019e5e982fd08ba019a0eccbcb12aa25b41f641ab8c6206aa0e6c89d1aba2a645038bc7172a13544854153816e23541df412b89ce0f04459406780ce126c0a9406782a622740428067107220fc5e88a0d17162dcc3388e7f1c0a2f3c0e688671082089c3938e2b0e4a3c643118831162231747b5882b1be604ac7aa82fd063203ac306850506060d04729875915c62a641f68fc90d061cdc68183530d1e022412881d9063215320eccf0503d207b417c8d1113c2048c7b98a2108de0d146de8f7f146211d42398e7b13a22a9425a85e103b109460338839107e2f445068a9902a6) (ReplayFast.packedGroup 6 0x50e6648b49072e10fc1c5837f074601cc6a9896e8257175c5e9851f00222fa43268bc881fb1bbc5e3859d0485039e00881b500be0c54069830104662b8c5e988cb1a0a175c28f85cd0be22c745e88327176605d40128b6316ae2c2c58880e710fa0a6454c88b3130613740ad868f02561f7a073c1750bae06d418a843f086a2c44664803701ce078402e817c81a7004407582c117a100960088bd1004a03ac395402597a600440da805f000e009429b800f03122b8c18a823102d22d14069803d0076194c021804517a2175c1d08d0511de31a4438887d179601743828a0d01fa30e45858e491c9e24541028d530d1e2f445038a99052d034e0da83150bae17fc0f0882b110a189c43c8bcb01ba034a07ecb45008a2c44585887113922452071c37b01c6297c02e8b45105605f204bc98112b1017e5e88699039501060da8011062a006c00f85d7008216e45138143008603f2020c09715c6017c4158b4517a6175c6478011003e006c71c864b0c8a147c5e881b5062a19c40a18099008628fc1b88d0501fa22141098a1b008223346b785e90b7601745e5813b01c613f423e409780220c540da809702872f4400f801b074a2f4c5718a07153238e42eb8653191e2c2c0a4413d97a617d429b8bb6823f0f4c1e88981113210d40468bd682171c2c40e87591c7e0382082c0df155503de3478bc481a70cec4a682a6819f18fc11c409981d60b02042c97b1ab21132037c10b00dd01364218262805b2f2c06f8a60801327847b582f2800f2bcc0168bd10132001c090868f191a17ba003cbd1000e0bf4004804d0bb60942003ca07013200b417e800717a21a64044868f0bdd013600382fd099a013404282fd000e1a5c5e6889d17a219c46ae408597a2001c17e8697009a2f340698085005a00242808bd31c6a2c7404c81210d1e17b418c839b0d261a2c067807314e227345bc837f0122023c07b8aef179a2554036868307d903de5e580b10402281c46b40b1865e2ea2036c1971b05013600382fd0d2e2f445c58099063200242808bd307361a4c34580eb0cde06a46db804d0976323421f8443086a05541c48e11006e2f2c39f81c504ee12a40368b8b149a2bbc6618b7280db01b450e869b01722734146829306122f8445083ec809b001c17e869917a22f4c3378009073636dc04c81a9005a140405882fd000e1a2c3498bd300120e6c280802d0bda19bc6db804d04a102c60398c0b06fe332c0678a0f183e0e241f6404d81d62f2c57e80b7096a129c5ba402d95e60bf4003800917a60e6c04c8319016200f40268501099210fc2218155038a00b4031840e809b013407b8bd1000e0bf434b804d179a034c0588003001214045e9839b0d261a2c07587bf14e2053c0828955175a1812082c489017215f40c48bcd113a2e2c1b0872112722d8c4bf8a730df503de17e80070d2e2f3444e8bd10ce23572026c00705fa2f440048bd3016203ac0d4804d05fa00242e185da809b01342ed866f0a020e6c24480b50e7600bc5778af10af50136264843f0886013421a40b181622bca061c95510e102c600382fd0d2e2f445c580090a022f4c1cd86930d1603ac05880c3179a22740698c8d137a02543df89f90b120272061cbd3073619bc44189931b6e0c2a058c00705fa2f442e180b10976323421f844301ee021c5e640b185fa001c34b85c317a200245e9839b0a0202c45e6889d018633ac3388d5c81ef0bf45e88b8b063200242808bd3073603ac33781f105ce00dc0368bf081872f3417e80070d2e22745e8800917a60e6c34d87bf0ce23572058cbd30cde36dc49d409985fa001c34c882b1662026458e8b168133001c17e86970d322f4404c8bcd17a600241cd8af30a0220ac2fb8b311716227406984cd09a2281c58b802f137a38cc2c3409d97962e34056832f1c4902665e882fd000e00245e9866f06ae2bc4337869910562cc457785f70a020e6c07584cd09a22c5c17b8b1d0b1a23d41e2830a80ab374c024c25f148a048a004c009009220fc41c851880930bf40038699179e2d140048b1715e2099a004c2fd000e1a645e78697010a2b8c7e485f71be61c945e98e0500121d6404e8f6b01322f2c6c082031c2601240218045007a00dc5e88aef1eaa015441e8b09076639fc48a839f13d627946ea80f11ca639bc07b4055810a381417e80070d2e1a640048759113a027404c8bcb1b022f3c0248043008a2f445c58aef1eaa2dcc5cc8af1040614147b58b4501d62c5c0588b23165a394c73780550186073473f40f18a0a06a408240c3979e1c947028d810bee37cc7098ae31f9238ac54c814d01e20fb43828d1680930bf4003869717a22e2c004889d15de021406183b30e6e09dc34c8bcf0bee1a4c345809d06322b8c42081c5042a20f473f8af317a626f47aa8e051be602646c08e1304063dac3ac8fc90e4a2ab452883530112047c5e5850517a603ac0d48afd066e02dc19f81350092125a08fce531cde03dc17e80070d3217dc18c854c81ef38ac078cf051c0a36043cc82851e3210ac6ba884303d2258c237831f1b7a3dcc17c8cf28093190c02440c3979e2d145e882fd000e2e2c34c85f7084a2bcc5e98aad14a213342688d9307da23041fa8aa6813300245e78085168a068404c8bd0810f2ce462a400985fa001c34c8bcf0bee0c645e986930d16)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a001cbd100062d8c0434003804a2f3c5e8803f062e0f341e389810022001c0128bcf173601a45e584b50a1e19c45e9839b007e01341bf805108fa037467b8bd1062e26240b6807302620cbc1a0812f017218140018b5716c62bcc00b83db04ee29cc25284ad14ee0e144068565024e196c325875d0559005e5cd8bcb004a2f3c3388bd3073600fc0408bcb1736004403484b501ba00945e7867117a60e6c01f804d06fe0144287812f017211f45e88cf7013a004400383150ebe18140018bd116ae2d8c5798aad002e049c2b28189001d02764c4831681031234265831717a101ce5e58bd3173600945e7839b0ce212342658316809b2f2c06e850f000e0c5404980731c9e02b40668080807f00445cd802517a601a47aa804115c63f245b38fd70ce22f3c5e5850f000e0c541cd809d179e0e6c5e580dd00a6360425a82c50f32001c71f850f19ee394c4918e811c0a00fc07083150b223c6c118823305c20b6c73f87611c5635e40268051005e102c58e804b00c61b7c0e2409d80be0dfc04980ad15ae1d7a040c0570916260403f875e80bf2f3c028802f08162c7402580630dbe07140ba8841168e0752026cbcb0a1e3dac1bf8aa50dc2393c0568d1100ae2d3c4bd8f930099014e5e78bcb0a1e0fec5c6837e808301a45798bd3173600945e7839b002219c42f9874f05b2001c18a80531796143c06e851300be00440298bcb01ba009418a8bcf16c60f2c1e783c913022f4454c85c90b96010202fc40d005e04941bf8093171a02b404e832f0916063c0c88689017e173c3af82db0b99014e0128bcf16c6014c542878d0f120fb2029c02517a62bc45778a6d01022c445878b9b004a2f3c5798671155e06245b1805d00be014c061405f80222f3c57982d90e9e2f4c1cd8b6f00be03ac3958bd080bf2c445878bcf15e62abc0c482d90e9e017c65e408182a22bdc5e8405f80220c545e98bcf07361a640e188bd10e204f402f40278102009c21a409981ba2aaa034c0a717a62e6c0128bcf073602a404c8af30ce20b645b187bf163a1b7c6658aef15e22de45ab801117a20224347836d01a62ccc5e386df02ea0c845e7839b04c226045e88a6d153220543c98bcb0906096c246848b0d9201a419d814481a700945e78af30ce22e6c05482d917a60e6c3df8b1d0dbe2d8c5e880890d1e029c5ab8e6504b62052053cbd3173600945e7839b01522bcc33882d916c61efc58e86df19962a14249848b00d22f440718c95013200945e78af30ce22e6c05482d917a60e6c5b187bf163a1b7c6658a850926122c0348bd115ee10fc0aa8089139a0a6c05c8b7900422d5c5cc8b950aa6256c069883d129a2c5c48f88790aca2c8c18d80a70c29034e3388bd3173600945e7839b16c62bcc05482d90f7e2c7436f8ccb150a124c5e8848b00d2034a071c9c3162e20f4069c025179e004464a8af7087e13342678155192e0e2470883ed0eda2f2a054c58d17a5029e369829481332bcc338864c80bf2f3c1cd88e102a100fe0708e6311f239e45bf4025804a17dc01f81a700220c545e9867100be2f444ec80990d36029c01b81c5040e307457940a784662f4c43689808133281c04c80a7140e3032053cbcb149e1e1a02fcb9b007e19c40088bd10132017c3268af280bf017c0038bd10132069c18a8389006e071445b80930ebe01ec0388af11bce184a02fc05f05562bdc5e580f90f2a1e5c1f6409780863502041c03d0416061a02fc1a70022001c18a8bd30ff227640ba843500be1a8c1bd8967072e163c34d8b6f17e6270427b85030c9623aa02fc011000e2f440d383150152039462088b713be087429e8553024227ca01fc0a715e62f4c01f805f190e00440758b45004a20ac04b8083073e065c0aa8a3f110a23341e18d2d0802003c19d8a10810720ac5a283ed0106079c37240a795c62bcc0088175007e178c0218bd300be321c0758b45062a15341178d0704c221040aa8d2d086a02343828e73119a2f2c4aa80a6812f2d4c636405f82ee2f4201fc03f17a23c1400880071c7e38140058453004a17dc6f9805f1b02046c7318825012e20f473f8e2b169603ac5e582891ca6248c41c883f141a21045718fc91c262e6c282872516ce3dac64a867115322d5c58483ed0c221c0c39a8457017206f41d28e4312ea34446ec8c211a86296c6e081ef14b600440ba8bcb062a3dac5e98f550f9e051c12f864308de3dcc25a831f025236f46568dd4812f004402f8b6316ae2a64069868f012d034e0088ae3168a10945798bcb0a0a2f4c32a8c230b1a12d454c8025168a2c5c5968b2315de2bc45b18b95192a364c6fc83ed12161c0c4a380b911a62a3204bc67909f61e9c3ce8bbb07d9017e5a281a1190501066d78300804b2f440e580d3004a017c3388041002205d40da831507a60f442dd811f086a1eb404b8bcb129e04ac41e8b450bae00446348d6f0312289c01e821f03c101060088bd31766175c28f805f01a606d446585cd163a039c41e8041046602342218e7309a50106020805f01a6039c5e988cb0bae004418a81b51a0a147c2e68b1d02ea20f443e8b9b004a19c40a18bd30022017c01280d301ce03f4465883d0bae147c0da85cd163a2ecc18a80430a9a28fc64380e3104503f646585d7062a06d4682851f0b9a2c740ba883d10fa2f445788aef01f9) (ReplayFast.packedGroup 6 0x254c5208bcb101e2f42027cbcb01ba013a025c04b00c2043a044c33b129a100201dc011012609d403f80710fe500ce046895e806338142b64025802200941148bd1140e386470b8769015e18545c0803115c605d401d800706262b2454c80ed15e62f4c34d83910cde030c3df858707b2071c5998089162e155441e827d061100960128bcd00062f445038e191c2e02bc30a8b8115c600ec5648a9901420f6c01980c6814300945e88a07153203b45e680031c32385c10780af0c2a2b8c0ba80070626086c4df8a9f159202c43b88af317a61a6c06780c3038e17840738653049a191407a80e3031a04ec050830881eb009400183130ca609343228b7301c604b4678817b0611039e564869b1c32385c30a89ff046e0da414782790069033e56480af004a2f445038bcd000626fc189800702ea02c43b88e191c2e18540678a99140e1444241882f0f622f3c282878103b1033e5778bcd000618441f683b31a2e017442f885b167203ec09440c795e62d745e9869b006a0a3c15a403382ea026c4cb8b73052a1a3c4bc88b1076600ca061c55f0aba194c18740af97a200846e48a07015e20bc280850517422f2a057c02517a2281c003876902ea0abc5e680030626024c0108dc9006225fc0578a9915de030c1188bd3016201fc038807b0fe6030465e40c3940e2fcc6ad86530aee186c1aa8d2881631d7c058826a81830c4c25e81bf086901ee03d8b610ebe02c6329823716e502be6838bd3018e0c5a018cbd1153a00c2050c34d05960b3c1a7403197a228044df8975006203d2019cbd30b1a3864579855d166639942868b1d10ba21845e788830ac900c6329876915c605d40038313006238b42f18bd302c62db45f98b808063194c5718175006200cc3b48175062600c41308bd117062df432989bf12ea12dc003868f0d860f6c4ff822913022f341b68dc90f4e26e44f7814b111d00ce2ac855718c22f4a018c653137e2f444ba84b702ea001c1898ac9166600c434786c307b627fc135823704522f345ab877106d21d4436b83ec80632f443298a0115c62ccc4ba89bf15922bcc0798bd30d3616341d18dc911fe1e9c1a8402580762f4404a8025179e00c40038313046a26ac0498175007602540128bcf17a22b245e98d0900662b245e9869b163a1ff2019cb17107e20e407c80dd17a6148431f8ac9000e0c4c11a89ab01261a6c079868f1a7226fc5c080050152386470b861517a22a64019404795e6270a019c313046a26ac1ed883f1072215c42c828907621f54147856480632f4c5738ae515e62a7c56480310ac237e450589fd0766044465385110736198c5b78586804b00ec3b48313006600941cf80a101621532012c033007608d4003876906262b240238001019e0092050c52f0049011e5a283b315e6329c050403397a202542b0800717a200ec31f817504de2e045648313012a2a640198a0512f2030c5e98d090f3e26ca019cb45076600cc57984711bc100ee5e88a0700762f3c3b48975137e2b2457185d7008e147c5e94047836a0c4c2ff854d008a2a640a68385074602ec32982970d1e08145e9403b8ed206d40038bd10626045401d8237046a08c41198af3140e039c5b9865302ea02ec0498b6104d601c45e98bb3008e0bc416f80730c1500ee5e88117007602bc01d80950d2a0c4c0da80c1022e14d45e840af97960c1c04a87830a6900ee08b8769036a001c189803b15c605d455480af0ca631045f980fc815f2f4408a8b73056e2bdc13482a90f3a13c201dcac9022a045c0da800718a600ec0578bcc80770c4c45680e30166194c01d8bd2822f281c5e84115800602bc5e640fd8a5602ea073c235046e08a407380b281f334dc5e540f7979604d416240e780062f3202cc0590869033600180cc81c722b40018b7281a70c540fb40cd8aee2dca061c53517a103063c9878f060102b65e78bcb15862f2c53680ac816321044a240ad979e2d143bf40a98566049c5e640a789d20c7204ecbcd101a23dc3f2409588ba2f4a048cbcf022e04d4711408f979e101c36e837e810303040ac818117b9019e18a806680e7281c662406d915a000c50380b280d3001c008404d998a2f42020c981176a0dea01fc22f1882009618a81550a99005e00b8dee8007000c5778af11bf22bdc5e8400397a6000c0128bcf15e619c40208ae30b1e2e6c1cd8095163a05cc5ab8b63007e0f6c5e8804d0cf21a3c044855d10562ccc58b404d97a600945e7867117360e6c57980030b1e27340bc803f009a29c4280848b086a02e464a838907da29f41d6404d804a2f3c5e9800315e619c4571858f139a05e4008803f011a26241ed85010736024404780950bf617b418a8b5716c601a4058804d0c96045410084f50f9e1f4c02e805714f21a3c21a839880d300945e98bcf07362bcc3388003194a0f6c04a8b1d0b1e31bc5778b63192a2f2c4aa806d15b20fb2026cbd30b1e05cc07b855a807f00445e98025179e0e6c57986710006001c2c789cd02f2024404780950bf617b40b9831516ae2d8c3af826b046600fc0018025179e2bcc3388bd30b1e27345e88b9b0a020e6c0bc8c9514e2122c21a80b907121c0c1f6403f97a22f3c4c4864b0a020c541cd803f062a2f3c1c48c55179602c402b8115081500fe1bd84110d1e021c556861b179602c4100401780e2)) (q (ReplayFast.packedGroup 6 0x38fc370866d05c500a618a804b09ea00ac014811e80df144455f8bc080db2bbc5788bc70009014e64880251bb1011e27684a0807f2c5c6538af31c0d003e0238b16800b004418a805302ea00fc002801117a603c40078bcf107a00f45e887b10a220e6c03c802f16a22c745a38d2100de075201fc03f000a00445e9800f179e01b46258af3022a19bc746406f80c613d2036c03f000a003c5e7801117a60e6c33788ab022a0dfa029c005045203ec59e8b1d15e6001c01f800517a603c40078bcf00a62f445e787b10a220e6c03c802e80a700445e98d4901260c3201fc011062a2f4c2c6800f179e001407d80f10a0219bc41e803f00a62bcc2c38b171666001c5e9866f0b1a27343298ca315c62f4461187b10d1e34ac5e28a47050601ba029cbd30b1a2bcc07d883d000a2f4c337858713862c5a01fc66f0b1a0bda002c0fb17a62f3400188ad17a2281c66e8b7315e62bbc5c1803f166605d42f18a990f62014c002858d036e09144dd806d04760e1441e8359179a2c5c1af8b1d06d62f7c299862b1282278a029c0bb01e2003c5e78501179a22b4008800317a2281c63b831516e6194c5e980f500fa014c1bf406d86b22f341f78e1f06be2c741b58bdf0a6625040c4891f06361f92029c06d01e2014c01f8b3317a6003c5e7839b0a0203ec41e8b17163a10340d28db9131102ee5e88011179a22b40018a0718ee0c545b98653153200fc2f1817516662f4c57983a50b1e06dc05d823b17221f541ed826b058609541b440bb8db20fb2036cbcd115a000c5e88a0700da2dcc32987b1153200fc2f1817516662e0c5778af319ba03ec5e980bb01820e942c781b7137619fc11d8e1f163a0dac29985d3031225040c187e481832f340018bd1140e31dc029803f166603c400788ad00220c545b9865301f62f4c41e8175179e0e6c2808b17163a03d403e837f007a00bc03183c702aa077a05dc58d01a901f65e688ad01d605d4001809317e601d413582e104620bbc17a807f00e20b1c5c680c1117a01f2029cc71179900fe5e688ad00062f445038b730ca601b40078bcf01e200445e98c7715e6339c0ba855f0b1a03d40758da7007e1ec454c868f0736140418a8b85129a02ec08b805306fe00f40ea806302ea2f3c55381d502aa0bec177843f0192022c26b8681018a17ec3dc4053979e2f3445680eb073614040498bf304d60104170807f00e20b1c21f80c900a601f603e87f281772cc405d403f97a6003c5e7839b179a22b40018bd1140e2dcc3298aef18ee03ec00880f1076e00fc1ef80f8807f321c01f40fb802e03c657b8bd0801f2f4457b8127023203ec0078bcd17a620f45a28425002203940ba811701e1003e09388ad170a2f4457b87b1140e003c66e8ab71582111c60441279796203c5e841198a2e005c62d859d07d903ee55d8a1315462a42016c02d002101ee07d80c703e901d603a807a8123046404840358cfa00d2020c0070081049618a89de819f006c0674099862a026208fc31518ad029e34580a6822f0c54130408b800e2002024c0490115015602a808a822b001c6634111800e0ac2085c10b04d903f659c87f706f903ee07d845e800f001c00840fb818e174207cca07167a2c745788681178e11b207ac011000e08cc62040e986da1a7a073c8b7030d031e0638bd081bf00f461440cf8032007435940c7812a05da057cbcb01ba12d428785ea815b004418a80a180222104415854c80d72cc42044061800e004201bc811090d005e5e98c8d002e00440da8c53046208cc44c809512a62f34001869901d633c45c4833b062a2c445718b7315e6194c6a68af115de26542eb8175064e2ecc2c4858b0b9a1564056818b130626443dc84f9133a032c3d680370f82026471c401797a62ecc0078bcb12a21e3c00b8061001e2f2c0508bcf12a21e3c1068b7703a602ba030cbcb179e1c1c5618c150d420d2c1274017968a2f3a007c6990bae01ac04a8bd1191a005c05c800f014201845e6894d115a000c0368b7315e62c44329899517a606d456885cd161e15ac2b48cb7179e1d2c3a88abb18be0fb2030c0c7179e0182063c5d7001e2f4c28f834900d62f4400880df0a122dec69385f315a213a426e81b106b6176c116828713260cc409f406b812a2f4403588a31aba000c5208bcc80d700446468bd1012a29040ba85d7179a22b40018b7315e6194c65a868f019601ac5888bcd115a25340dc8af115de2c2c5e3891f153a37a40ab406b80d6310200bc0170b262f3c5d98bd2802f2c4c00b8a41179a22b40018b73140e2f4200bca41002d02ee42789b2802f2c4c5e6801700da2f4200bc6991626194c5e68bd30a3e175c00188ad002e2ecc6cc8bce802f1414008800f17a235741908175132a06d42e685690ad6005c63880ba815f25445a2883d0449003e1e58bcf015e164c0088079179a2534456800317a61c840c4811f0a6e003a057cbd307962f3c6cc809515c602bc5038bd0815f01e45e68011115a000c0578bcb0172132c2628b730ca6147c1e883d31302047c063851f07a20f4c4c0811f132a15bc2d440c7932a16a42b88488815f2f441e5880f179d02865e880a117961e3c0e08813179d028605080110d3207ac1e88d4c8143004434883d301422f2c3c780e900ba1dcc5e78389129e303c3a683ec8143226c5e640618022) (ReplayFast.packedGroup 6 0x29c08080ab0022040425a850502ea045c06e8315035e055421a80c91c8a15ec4c88b8d026234841bf40ab9a0a21f40088175062a02f41d184e1155a25c2024c011179a020c0ba850d108220fc5798aa7019a011465a8a991d05002e0088bd1015203dc5778b45084a012c06e8b33017621042e383411c0a37cc73f85e315e204744c18e650bc217742bc8f55000e38fc229802507d22dfc6158e2b00163c14412882d01822f345718fc91ca61fdc0558048813b05dc5e8404b97a205dc025868b0d262f340418003013a194c07d88af11622bbc6c9837c813b00445e88aad0152020c003817517a62d1418a808b13fe2fcc08483db020e040c04e884115e616d40078cf503aa16242c5869b018a2f7403184f9094a147204ec011000e2f344ff810701162d1418a80030a9a2a9c59980bb1cca2d04458833b013a115c3a28c04809700440548bcd17a2020c1768003046e04643298aef05be05d45e98b4501ba04943458505024e00445e880a901ee0bd473f8aef15e20c54176811d1c0a1a2c34989d1025200445e68bd101062b8c1768003046e046432982df15e605d45e980dd0d1e28a40db8e2718ca3794025858d01f104a654c8f5500220c540038bcd15c6153478280251be60fa45bf8e3f08a61d846158e2b169603040ba8fc91ca6197c07e86bf1b0227947098be31bb2350c02441278766003c2c685890b1603e2092c31717a1012652d8049010a11bc08d8dbd1ee632147b5411d9ca6001c71f80251c0a37cc1f48b7f12462f34138810d9c2603f46c040f980222bc45778315179a0c5c07e869319362e34656837e81ef016405485f681db004406e8505086a035400a81ba81d3321c06a40958022001c18a809481ab00444c0803306f502a600b80a881a3020c65e40b38022001c0498315179a000c07c8e7d0fad02a65e88c5b01062c141f6408f859a0042041ca0717a1016657180d480132f440088009179a000c09380fb0ca60e240cd8199000e0c5454c8083179a000c09380fb03322bcc059819b17a60a2c3298d191532066400b805903362f3c208868f1bf204a436c40839302020c019804106f60f6c0b68cd30cb637e40048127179a000c6da846d01520742041c19903360a2a02cc06b0a2e1a3c174400980123d52025c5110a0a2a3a004c011179a000c09380fb0ca62bcc0598bd317a22df45c18a9901da016441486e9166201ac48d83510d1e288c2fc8f8100122c3c041870513d2279c00b8a8f0a222b0432386250b7e251c3f288750312012c2fa8787144d020e0088bcb01da2f3c0418483074603dc5c68e4f13ee0cec6d44083979e120c2f9839b080e023c074801d0b661baa004c0111e0a001473f8e531b023a0408585af000e38fc0708bd30bf22f2c0cb8fc907122f344b48e65179e3c6c58e8b430906047447c8e2b1696002468889230f32012c07b805b01a100260088f6b10862f4c2c88fd7062a1d8c4f08009024a11bc7c9810d082236f44c08f730066048c0208093145901665c18bd30b223f5c7b58f050ca62bcc7e48e53179a00140038e3f004a39fc6f9805902ea0fa4041803101c2398c49187611bb2077413d8b4b0ec601f4096868f12fe288c0db8da71f0216342eb89631b6611bc6a1812b021904b60028e7f000e38fc6f983e901c2020c72989231cc600945e980590062077413d8dd902ea06642c88fd715e63f240cd8bcd025a2bd46fc8128825b00440028e7f000e38fc6f983e901c2020c3b08f0516961d8c03e819715323dac4d98245136e37a40f285ff08da39941af835913a60dac4da80091a8611bc12f810d006e3dcc0a0412b84be0f52094c011138604045998ce701ea05d454c80ed062a11b428886e714f626e41dc8bbb00ba2f3c7278407017a13d40648154824f281c5e840058f060012025c04b002103560348bd2810b08440fd808501cd031e06380d4800b031c00240e3818e038a066c0c7019902c606380b0824b031c191411b818e0c7a086c0c7021902ce06380b28233031c5b94115818e2dca07dc0c716e503e611b82290e4103c61488a2c81d30b445e740e785762f4206fc42100a213fc27a40ab9b0238fc7098dd91a86390c51e845680db02ac5e9406180c2004403682350126370a06ac011012627fc3298b731919034e06e834281831d8c3f0409f9b82075a04ac49d082e351a041c5290235008e71f89e100aa048c6a180231c82035c6e48e5080fb07b44d787e080eb004401e82eb1bd101a603480590f0603c2034c059012a1e0c0024059818e00440348bd102ea020c0d38321140e01645e5897701a603743fa8bcd00060304345807d0042024c04f8075075613e42858be50bba256a03ecbd102ea281c11b800316e6194c57980111796020c34d81b700fa26042688a5e81832f445038af115de37e429a407d82ea0044041807d17a203a40738aad1bd101d6034809300ea02c40388bf680b32f44039801101822f3c0348bb9179a000c5e88175140e1fe419080d5012602c45778af100fe01c41e28a6d150a01643f940d5802203045e78af302ea020c0d383210d3603543f78b4109a22f3c2fe81f90861035600887730bfa1fe41198af31302262421f839505ae068c09240c197a22bbc578857a817720f4286407d80222ccc4e180df0d35013e251837e80972f2c19e804e8057))) (q (q (ReplayFast.packedGroup 6 0x27ca005c5fd17a5002600880dd01062f440058bcf00120cf402d800d002a2f4c00987f9096a17ac0998e3b00e5004e5718bcf17a601a42fe838f080a32bc0ae400d97a2020c009800d153a1fc2006c00d0012002c5e78509076e1ad45e940138022002c5e78009015e143c008801d0016002419e80dd030a2f4a006c0110012002c0698bce8013003400984d10011004e5e88316801b00345e88316801b00440048bcd01062b8c0058bcf15aa2bcc0ba80dd062a000c00680130042009c00c8093011a0dfc018815506f62d040448d7d115a038c0c486530fca022c07782bf05922f9200cc011001a004c010802700162f3c5e6808300121a2c349850917a62b54579800702ea037418a800313fe02c4329864501c60c240d78019179a2f440418086803300ac00c860b021e01c425d837f05ae0352018c43f05ad00ae0088bcf096a04e45ba838f0eba1072013c01100162f3c5e68bd10106142406e813700a210b40434021802200340058bcf0a122f340418bd315aa2bcc0ba8003046e260408c8001072a10fc16b8af10ca6004425a80a9179a2f440058bcf01ba001c18a805f06fe024c13580fd0539004e00880090d261a2c0058bcf0a122f445e6808317a62b54579800702ea0c540018193032a04ec06f84dd004208dc4c08119072a10fc51782d70da2194c009868f06fe011454c89b91366024c21389c304d602fc28e4021802213745e9800b179e037c006850915e600445718007027605d45e9800b179e037418a80130032194c5f9837f0d36023c07f80f2803300440228bcd0106000c07d88af11622bbc1be83b319b20974216400d80220024349868b00162f3c2848bcd17a2020c003817517a60c54001832f05be0034000843f0a46036451782d70d1e00640c980df09ba0dfc0638bf3007615dc32986fb1a5229ac2138dd680330034004800b179e2f4c291843f05ae28bc34780d9072a000416f832f0022002c5e780a9179a2f4404180090d161a4c284800702ea2f4c18a80031532017c1bf8093018e31fc1d585771a522a443ae84270d010036008800905be00cc008800b179e2f345e8808300120b7c00382e50676142456a817517a6037418a80030d460dec6be8189001a04ec06f84dd0026011402180190126031c05980b111622bbc05c807f010e0ecc6eb812f1802108c583891480332f4c0058bcf01be002416f82e506762f441bf81650836023c5fc84f501fe2c7402e85470241004e008813b0106002c5e780dd062a043c5c7809907b60dfc34d8035094a023a006c0110152020c0048ae30d162f4c4c8818905be0cbc349800b179e00343298645088a1d742ee8c230d1e318c009809b171d004e00884b5179a000c041800901f622c457783b307da2f440c482e50676037418a8aad0cf21e9c04b85dd00d626cc4ad8b07044221e2006c33b02ea2f34001808b1386157c2ee808117ba0b243f288b10b0e3992004c01101062f44054800b179e009c00a800d000e0c545e68003002605d40338bd300720184049816101622c1c5848071058e01fc00c8237049a0da46f080cb0fe61d4400483ec8033004400380390106024c18a80270152004c5988175179a000c0058bcf001a019c030816101620af44ed8f051ca638fc0128df307d201647028b7f124603846158b190fb2042c4128d7916523d5473f8d1101823c6c4f08d350542000401080191f922f4406e830517e6031c1a0864b0aee01dc0188123005600f60738db1015500e600880a9179a004c5988bd302ea019c599800d01ba020c01c8011001a004c0ba806717a61a8c5948b3300820044054801316622f4c0058bcf072a05d4599808317a2005418a803d1a42017c0ea80c900c6095a020c37f0d360db46114039930205540b088ef0baa038c34d8b070ca6003a00ac5110a123682009c00517a20c5c00a801100162f3c28480a917a600345e880dd0106001c18a8bcd0006210447785c7046e08c419783411c2205d4009811513121a8c1ca843f0ca62e1c02f8d2705ae0dfc3dc80930abe0eac2ee899c802b00440058bcf0a1202a45e9800d004e2f440418007062a2f340018b17163a2bcc0ba8013078e0e5421f805f081a349c51782d706fe13a426e868f096a024c4db80b10756306c36c8c5500e20af45ee83411635004e00880dd1c22092a006c00d0026005406a80d0804f00440058bd101ba020c5e68003000a2f4c013800d002a0e7c119808d15da02b401c80270ca603d201cc0fb115e2bbc1f6806500220d045e7850909ce0edc0208091012a047c27a8df90a0d009e5e98bcd0106000c01382370462045432980390095009e008800b179e03745e9850f000a0c541828301065e0d0402480cf0122012c5b88041012a009c02b84f4804f00442738bd3179e0e6c11e809509ea009c4c78227164e011c027405780ae1a8a020c0410021012e0418cbc809300440058bcf000a037418a8301076a0552020c64b0bbe029a01cc01100162f3c1dd850916e210fc1bd80391c5d002e05485f7001500e600884e7062a024c08280390081002e008804b013a05d4005811715de012468380ec809301241f683b31a3102ae01b846f0235012600880dd17a202a407b804b013a002c0248bcd01062b8c0ba811717a62d1418a819d073e065c35180cd0ca62bec65a8b09001e) (ReplayFast.packedGroup 5 0x20c043400197a20c5c571801101ba0054420883d15e600041a086930b8d00060088007001230f47298e3f0016381422988f9002a20f473f8e2b103610ac0068d79179a2f3c0078f551e360c540508f051a6a00944158df307d22dfc49182a100fa344441c8bd30026163c00d801f0b4a3f247eb8e1102de0e940418003002e08dc1198981022a2624000843f145e194c0db83b3021a270c6ec8d4300aa039c237886900f607cc46c80371b622a644c68e410cce198406d8dbc802f00440038009187a394c71f800b1c0a114c47c8015107a39fc715881b085600346bc8bcd179e003c7aa8f1b062a02847828d35004a20ac6f983e916fe248c150807d1a2220e441f88411f9205bc00d80dd010623bc052868b07da067c08680cd1bb2194c6a1865b004601dc01e4015802a0044004800d17a6004c5e78e110a46035200ac011179a000c0418015022a08dc4568019000e002461e8e531c7e002c702845311f239fc715881b085600346bc88af001e2f4c009858f0036007c2d28fc9179e3d547eb8e1102de3c6c18a8025002e2ccc59889c30caa37cc325868f07d22dfc4918d1112f601f407480d51e0a00040868dd91a860154073846f10d201ec0f988d9006e36c45e280f10161005e0088009179a000c0418015022a003411b8bd300262f3c70883a50066005a00cc01101ba0d043498904802f020c1bd8989087e28bc06c868f15321f7a00acb5d0022194c0068bcf1c220024005800f17a6004c07a837b0b1e1a8c4e1816f036e2f9c1ca8bcd13122e0c5be8509074a26dc58b8015163a2d0c4a385d3081900565e68003162e2c7459f8b430806160c206805d03121f94140887b0cfe0cb4699400f8012007c00d8083179a000c2ca81150ca62e1c71c8bd2801b005c0088009001a2b8c003816f168a0e940418315179a000c5e9858f1532003c004800d15c62a645e98841107e2bcc00c8011000a39fc0038009187a394c0128e3f001638140068df315c614ec6ec8d43062a02847aa872507d22dfc49180531e0a296c091845311f21f640428fc9103611e441681fb013e11bc08d803715422f4c6e0801515e62a64009858f074a020c5e683db011a00d41bd8989000210fc51783b30d1e2c243088b9080330044003816f003e020c18a8bcd000602c40518aef16120714066865300e9003e212800f15e600fc06186530d1e138408a8bc51a3a08dc32040158022384455081c901ce11bc08d8f55006d004e11881af02cd003600b85f6801700240418bcd15c605cc00580e317a62bcc329858f107a157c599860113e5002e51c8ae300162f4c2fb806880172f3c004800b15e6)) (q (ReplayFast.packedGroup 3 0x5d40d981550d460e5451782d70d1e003c1ed8bc50faa194c0af80d700de00bc60585ed0401003e008800101d608a418a800700523522006c011000208a404680b50f85002e00080090a22000c19b8bcb157e2b0c5e780790022000407282e506720cac5e980eb022206a40d984350d4635144ce829304a5000e008800100062f4c0048a7917a2281c002800704520c543fa8b4119162f2c1958339099a1a2c55f8ac3179e19bc59a839b14e20a4c13f806d02261d7c2f683db04021b7c52e87d4801300243be878107d900265e88a07153a2a42001c0010022001463e8bcb17a2281c4a9804c80032f345e880011796) (ReplayFast.packedGroup 2 0x8bd1140e32f2000c01100020024288800501d608a418a8bd300160c14266800315862aec5e5866f0ace02dc016817f05fd000e0088001000a08a4075831500160c14268868b099a1a4c260800317a600240088001179e03ac0068a790a222f4450380070452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408084808002400000080002000000000000020009000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408084808002400000080002000000000000020009000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408084808002400000080002000000000000020009000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 84, 87, 101, 157, 175, 202, 205, 219, 227, 230, 235, 243, 250] 0x408084808002400000080002000000000000020009000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

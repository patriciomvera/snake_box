import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124898))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8569236)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc157b2f4)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1a233c668cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c4e89b)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4561234)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f879) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578ad) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10f1cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235464859)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b454831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3a472865)) (.fork (leaf 0x115195) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xba56d236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14e29451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xca58d240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0xde1b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1161b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f23c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109153) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431825) (leaf 0xce595242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ea3945a8a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x20220430841) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ce19c31827) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba354668c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120890)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f636c6989b)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x10f1b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11e88c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x16625449883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x110197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10315d) (leaf 0x11d80a)) (leaf 0x1171bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6584f)) (.fork (leaf 0xd618c2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2644a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5563234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x2022043f841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d459835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15626c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc05792f0)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43a839) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcf597242)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda19426845)) (.fork (leaf 0x1622bc54831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd65a5348)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc48831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1622a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba35462895)) (.fork (leaf 0xf21dc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431843) (leaf 0x120810)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c698cb)) (.fork (leaf 0x19a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da3345688d)) (.fork (leaf 0x10d1b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1da2f4568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11e80c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a83d) (leaf 0x131832))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xbdd742e6)) (leaf 0x37c3f8600bf1742d84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b43284d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ba36c668cb)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de344678cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f636c5d89b)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x10616f) (leaf 0x12a824))) (.fork (.fork (leaf 0x109147) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb4d62234)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043f861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d239462865)) (.fork (leaf 0x13e2644b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629451883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xcad8e240)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xde1b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d459895) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d42a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x79072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xced96242)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x10a175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba15426845)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd5da4346)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1181fb)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb9d6c236)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc9d8c240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x19a2744688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1141b3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6a054)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc2d7e23c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8a1)) (.fork (leaf 0x13625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3b86f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x85)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1b235c6a8d3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da394568a5)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1762744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb5d64234)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043c871) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc56831) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d459895) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc4581300)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1131a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11a804)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc32855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x4f01e)) (.fork (leaf 0x1762bc5582b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc0d7a2f2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x122814)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17a2ec568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462855)) (.fork (leaf 0xf21dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a844))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb7d68236)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b899)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1822c457891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x124818)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 2 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7a169cb430ebd0b463098b310c290ab61568a9c859f16e42f642cb95461df40fb42bd8dc22cf437142ad8bda2cc42f542ab95421ad459e86b28553044409342a790ba2d4442d42a38f8629344cb426584ca2a9a14fc279035507d60fa8aa2853b22c40914133826619ac55441ff83fe2a8a14dc3c103550a661d9843c852f0a34144812084b30a4412c4287826e1c5c32e8656850b2a8c10381fa850719dc37042578d1e095a140ca4714ca09ea13fc76f0eee2ada13ec85f169a218a13dcb5b148509e64be897f024509de4378869024d09d61da849284e717c454e42719292255455b426391de098a137c93312562ada132c10911a2098e479812684b717d454e4259851e048212bc67712fe195a128c6eb16761b92120c3bb07aa2aa4530823c847f2bdc39d423d8f8208ee4ef899884730c4c1888120846f0f044bd8aa882132a9c466810911a108d6187830d024108ce16f82e5024908c678f8f2e82ef05dc6be422f82ee35ea116c1771af108ae0bb8d76845305dc6ba414f829e326a111c14f1931087e0a78c96843b053c64a421b829e324a0aac155191908560aa8c8a8427055464441f982aa321a0f9c155190905860b08c7083e3058463741eb82c231b20f4c16118d507960b08c6883c3002c63041d382f230220e8c179180d073e0bc8c04839b05e460141c9813a2f9a0b8c17117ad071e0b88bd482eb05d45e4417f82ea2f1a0abcbb902fe055c5d541c582fe2e9a0dcc2570f8a2aa20d5ca6b0fb227320ccc28b0881065e3758b290dd1065633a86e8832318c43198ab6831f2aa43df89df133506263df89df0fe901360268120830b04d42bd889d0add05ee6c78d910fb505de6b880011ae5009e1588027057105b655086bb163e1ae20b4cbdf17c201fe2c2807f154d0586632813718cd055664086791905054e64e8c9f02a31a54550414f991e0514648409f98a2313c6118ae71849002e0058c4b1871002e0c2809f02f2302c0b38bfd02ee2fb40b88bdd02a605440aa816102d2053c0058f2d1e562db2005c00b16f5053e0a78b8882d305a45c9416182c22e820aac155176105460a88bc082a705b45e7409f82f2059c04e817102ea307c6108c0f18122fe45fd8bf117d22f5c5e4817b02ae054c5d48bab174a2e6404f8b9682f72ee45da817a830b05e40b3809d186a30dc6118c250306306c6048bfb17ce2f7c5688be0830730946118c0d15c2303a0bfc17f172a04a45cb417f82a62e620bdc609153d05e65ff81431801059e04e817717d502760bc817b02ce055c0a98bbb177a2ed45d48bab174a2e6404e8b9682f705d45e5417982e22f620bbc17702ea05b45e6417782e22f6a0bacbc300062f120b8cbd1026a2f4a0b6c15102ce2efa0a8c15502a22eba0aac16102aa2e7a0b0c16902c22e420b4c16902da3cac7948b6a82db002c5bc4169829e2e1a0b3c15102ae2eb20a8c15502a22e720aac16102aa2e3a0b0c16102ce3ca47938b6882cf002c5bb4161829e2e120abc15102a62e6a0a8c15502a22e320aac15502ae3c9c7928b6682af002c5ba4155829e2e0a0a9c1511716054c0aa8f231e422d8a0aac00b16e1054e0a78b7e82a305440a98f251e462d920a9c00b16e505465c0814f95322df2005ca9516dd00260048b1d001505360048b1b0015052e0048b19001505260048b170015051e0048b110015001e0048af9001500160028ac7000d05160028ac5000d050e0028ac3000d000e0028ac1000d00060008abf000504de0008abd000504d60008abb000504a60008ab90005049e54d8a971565049654c8a951561048e54b8a9b155d048654a8a99155904560058a930011044e4b3800a82231fcc003410f8fe2001a086c7ef000d042e3f6800682131fac00341078fd2001a082c7e7000d040e3f2800682031f8c00340ff8fc2001a07ec7a5000503ee3d0800281f31a1400340f78d02001a07ac67d000d03ce329800281e3194400140ef8c92000a076c5a9000d03ae2d3800681d3169400340e78b46001a072c5a1000d038e2cf800681c3167400340df8b36001a06ac599000d033e2cb8006819b15a400140cb8aca000a064c5630005031e2b080028177157400340b98ab6001a05bc559000d02d62ab8006815f155400340ad8aa6001a055c551000d02a62a78006814b153400340a38a96001a050c5170005027e28a8002813b144c001409b800e14440024099800e143c0024095800e14340024091800e142c002408f800e1424002408b800e141c00240898006141400040878006140c0004083800613fc0004081800613f4000406d800613ec0004069801213bc005406789d20022032c4e10011018e26e800880c311e4004405f88ea002202ec3ab0011016e141800480b30a04002405784fe001202ac2410001014e0a9800480a30534002404f82960012026c129000101260938000808f0494000404582460002021c0a5000901060518004807f0284002403d813e001201dc09d000900ce04d8004805f0264002402d80d20002015c065000100a60318000804f016c002402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xeb609c83b08757276c4ee83ad0755152e09a8071061201aa2a3c13505e50a6e1d9829a880f101c20581ae831300140c44257826e095a29bca9d0bde2cb412d41fb95460d4457881fa850f25fc14340a78286029a003c0070f3d14be35e8aa0864f0c9c553452780021eb20a4c1491449148e4cc8aa88a3f052c53944e5800a1fd20a6c14d09c914762f68a9c8a3717ac54e45198bde2a7228bc8d3154d14564678aa684870004121451391a22a9a288c0030abd143e0a3896c87df0fbc554450d826e04aa194c329154d0cae1958aa68a1705143464509826a01aa069c0d31539035e06b8a9c81b7036c54e4031825200c21f9c3f315510fb61f68aa887e30fc45544507826e195a282c99b1551140e4ce8aa88a031ae455044ff8d662a8227ec6bb154113ee35a8aa089f3267c55444f7932a2aa227ac1fb154507f60fe8aa289e7186454f44f1826a15ba277c61d153d13b63098a9e89d7186c54f41eb8c2a2a7a0e7c617153d002600484ec82eb07ac0e78c5918b6027c54f8c39187e30a40ba84e9981a174460741cf839e30e21cace35072a38da14ac293052a0482273cccf0dee3342151c2a31551138e1df812089c304a43fd85430a3d0656377819489bf094407a86f3024d1376481890b156d12d625a8bb6839f073c62142db85b63bda26dc2db1de905a60b48be2891f123c5f9440d837e06f4092824f081a0ae2269c19f15d6068a268cde305ce3792264ce3511ea38da263cd5702ce3552261cd291a0e343a25fcde310e237921c0c2b915920ad21b3c253064d0d8e1e5822788c207420f0ca4b148e2ada0e8c43f160610da0e4caa904a612cc1f740dd91e223b455b40d9953a037456480d883072aa4129849f07dd05e626b81ae82cf1e341138aa282c30e0447a8aa682ab2aa41dd844b07dd053e094851e826704cc55040bd913a2264091409d86ce0d8c55a400b897e130c0a7815502e231fc0b081d10392002c04e816702f23184631818303c2303c6068c51189e2f7c5f080bd0bae2a720f0cbe717f607846078c5117e217e454f41e198122fdc6038c1d186230e462341c98392305c0f0809f185907460f0809f03a230c4624800b18c5130e0a98ca8897f32ac65d41f182a6329a0b8c1f1097e073c624817103a230ca25fcc5f039e310c61c41cf82e230bc616818302eb055c609417182ae072460c4157839e12fc261817102ea12d40ab44c382d22f9225fc48f17e912d65d98549176912ae6b180071ac912a66ce80051b3d129e6d588051b59128e54f8e6512c2399a24dcaa109362aa47638a0b1d91126e763844d1d910b6e16d8ef314a23bc216dcaa905b51256787814d1e21074e78b80091e3107460e48c1d03a6123c0b38bf88393074424a8169039112562478bf682d32f7c0b48a9d00fa2f82248c1bf033e01e403a8aa7126a2a720efcd1b03be3472247cbef012e2fc2246cc4f18a2190c31e8126891737746f88df31bc637946eb8b071b99122609384838286049223ec2670526090a23dc52b0d7911e633a86e688ef15f439d447593e2275a20fceab083e3ab2239c879024d11c6554810f020e2662237c5af0a4a147a236c8a30af215ba235c5fd04e5118e33c8097035d116e54f8419089316b42d7812281771b9407a80bb024d1116554899b1692267221aca9f01c203ac30a443391962a9a07ac6e101ea1b92216c30305f20492215c4d70842108e028808d0249108609d83b08333117c0cc441d94a22aa220dc6b71541106654f861707c6105e3118126881b06ec0de81c1024a0bd42068ab480b70ae40138aa907e60fbc02d8053024910565268aa8882717cc54e4411895607040cf440f827e06ba206c44705ee0ae2096c1bd025a068a204c85b138a1b8a201c0b1016604821fec3d307a204821fdcaa70f8624c444d83f5949a0f6a1f3caa711a22d2446943e3953e185c06a861287c308cc15943db919a2a9a1eac49f0776124a1dac99715510ec60de81b480a306bc0d98051075f06fc09243ad8c7e190455b43ab93c227744ed89df024e18e431d8ab6874f3aac4f18eac874b242448781268747067456781a0874310fc5828438873f133c2494237846e10e214ec8b305390e6e3fe812287333be426c8efa85a72a8c3b482d285b73bc477982db14aa2a9a1cbc6e9164a1b9a1cac90111fa049a169caa30d2216c43c482d2872712cc193437f93ca27ac55b437d99aa339a1bbcd1b038634721b9c68f05050dbe312862706390db61e3845f086d0d9646a8aa686c31f6450a82a686af1f6450a89d886a71f5c091435183ee2a8a1a7c42315690d364e88b4d13a90d2632f8656868f10dc589843a868b3b6c0a48edc86871da43be81f715450cbe49d832e86831fe4494433f9c6a0dac71b433d9d563ab44f889f3024d0b2e3b482ca86732d0c52143379c0e387219ace71028e39ca196cefd065903f63ea80fd13a50cce3e78126865f16cc3fc8b5b12510b5616a8f06865b0b54782432593ba276c55b431f8b6617ba143c68f0cee0a1a18eca6914ca2ada18ac619164a186a186c9cf16c2274a179c5ad0add0bc6332812685df0eec55442ed95421bbc32c86bc85d71bc437a8ab685bb052416e42e99d56106c75642dd888a104c22a847a85b73bc425a8ef285b3287421b42d790ca2ca443142d59e02052c78142d185a2) (ReplayFast.packedGroup 6 0x3904728466b9afe09546c0466182be07d232ec45f0881028e05680a303d505860b081248cb716bc25182d50ad607c419681d28cb319a427f46578d1e1a4c091465599f6343a329c4610c890d862a283608ca315dc27840f9876a03e427c464f89de2cbc0e7464d8a5a188c209464b953e18842c784f28c9316442784647953a160c3ba851c8c8b057c21b44b782be11a421b42059546081410b84f4883b12dc20e45f9954e16042fc4643817202d428c463d90fe21ec55b45f59552177c2fa463395522a843348a0b0a05187650b843a84ab06e412a8aa688e711cc3a287490c3911ce3a087490e961d142398ab68c3b21f4093461b9552140c2ef80ad016e13fa30cc1b115da06ca30bca170875047e3e084f6823b047c08e8ab488d72a742bc846b0a8d04e60de81390bb5185654e83ab0bbe14ac29b4613812e13b2308caa9156e0c9450285048c1f0f8c0e780b90bbd183611082008c171ac435784448177216c42f81010175182612886f50de20c72303c529029d0ede1dc83b7024118160b3809709d9180e1598afd056d18060df808d036117fe553857b14c217e655387c30b7517de54e857f0c4209ca2facaa909f2140c3df85f38cce049a2f8c50302160ed22f7c92d12720c922f6c97112e6048a2f5c7b70a4d178e22585d68bb325c42ec45df93be278409345dd8b16154203fc07f1539176e0da8adb036d17663dc85528baf10e4579844089c70ef427145d5812e16441ac45d3848e090a2e7c26b0485172655384a500e60c9a1e7c24b04850f361e783cd0241171624f84928763024c03783b0846f25bc11b844b1551170e4bb89790245170649b838d154d16fe7208e43067e38a47058e148b772a9c49883da8b6f112c1d981988ad33a3475045679d1a3a72115ce811cba08aa2b2ce391c95158e1148e2a8ac33844715455f9c2238922aecde91bfd156e0bd8dd28ab336f46e944ab9b7a3762253c4ab094d155e6908d34898f348469d41f383e6342a254ccf71a15126e67b8d1083cb0794673449599aa33b2244ccb1198d01c60388cc0875332c46604345863215a471d43198452159c713422984521594709422983f2158c70041f9838e131c6f541c782f612a46ea417b82f6071c0fc82291b0d05ee0bd8dbe838f0c0c0e385611a990c0e10d855f1a6d086e10d855d1a45086e0f9855b1a1907ce0f9855919f107ce0f2855719d107960a9821b19ad054e03881f3198501c60f28153196501ae09a80b100e201aa17cc30310ee220417c848885e722bc2bb81350e321644179421587520c620abc157042905fe0ab8c3f02fe126c62b41e582ae079424a8c4085b70d1416d44b5896a0b6a2b6c3450ad916be25a856c8b573aa475c45a99d4e3ae22d3cea91d6d16967538eb68b473a1c74c45a19d0e3a5a2cfce55045d16767188e468b3738cc72245999c6239122cbce071c3d16567048e1e8b27377c6fa458d9bc237d22c4cde11bed161e10f8dc882ef35040bb45859a8605da2becd171a5515c668c8d2c844733c4681400b8016338210acc3f03c9055e10a8157182908566088c2a83a73c240e941f19e123c320b8c171199507160b88cc8801705c40058ccc82eb071465a41718ae207c4111821502ea05c463e4571838a32e22b7c1c5196d074e78581d285ab3bfc16a42db9dde0b6a2b6ceed05b5136e77584da8ad73ba426d43459d8a0d1225acec30689128e75f84b4891f3af4247422f9cc608ba116ce6104590cd672f8335094639aa19ac3351ced15a671185679c1e15966fe85639bce131e6e884a982f636ea10fcd8d043d08766c5821c8427362410944a79b0a07e20bdc229094e12a46c1817b1b2512a62548da0894f129c6d741779aa605da0f4cd5103d107366a781cc8957352c0e342298ac208a42558d49098e3562255c4ab1acd1586699855f9a3e1576684855b99ea1566672855799a6086e65f81f382a632ba0f2cc5502fd054e24d8153043607cc63b8c5303c9054e0a98ca0893730f424acc11184d05a65d2816884632e8c0b441d38462074c24a8f1483a7074c78e42318462126c24a8f128937074c78d4345868a3b6424d8ece868b0d1477144b5896a3b5c24d8ecc896b0d14770448f891e3b5424d8eca891f0d1476f422f845e128c737422f866a39ea116c22d094639b2116c3351cf108ae11584a31cd108ae19a8e74843f087c115817b1b3508ae2548da8843f129c6db421d843a087c0bd8d98843f12a46d3421d894e36d2109c213043a05ec6cb421d89523692109c4a71b6507e60fc821302f63652109c4a91b4507e62538db082ef05dc0fc84c71ac107e62558d6e83d308bc0f484c71abd07a62558d6c839b08b40e684c71ab907362558d6a838f08ac0e384c71ab5071e2558d68838b071410f817518f6084a0e2c153194905fe0bf821d03f207a463c417f82a6328a0b4c1cd091e05a40e3817f038a12d2299c53300722a721e0c3c112ea2aa22aaced1142e3b4a0adce5b1cb2056c72c838d1cb5056e49b8aa6809b29fc551843b08820594026412b826e056c09e812a88eb1f3c23a4553800220043ea87ac8aa304d42ba856e88f31bbc23c454f826a01bc035447d800211f223dcaa10de611ea236c13508d911be094846e882b091c55381b9049210544674349826e0d222a6c135012601aa1d8c13500d5))) (q (ReplayFast.packedGroup 6 0x8f45544293883a12e2134c29304d11c9e14783c90e4d14fe29f87668fe322a4324452990ee10b4440868c89c314a42704745884e1d12125c3bd060a092c23e47838f062a8a386c70d154d05fe1c4817e8bb322642ec44898ade12223f7caa9149a17c23f6c3c9079604823f5c45708ca1f723f4c3fd04851f9e4498a6b0d311f961e087e394d609ea3f0c2590fbf112c21c4269879209a23dece510459012e3de8aa88063012c01847dd8412080c55a47cb879a09a23e3c54301751f16298853305611ef62ef86670a45151e2bc85468f771bcc37347b1816e029437547af840e067a06dc0db15be034a3d6c3c3078a04823d5c15b0b411ea66dc8dc080670bf41808ab4805f00bc019819e8e472a7403a80d8866b38f4021c7231c9a0cd2020c9f71d5900fe01f8043033d00f601e8041033d1e9e54e8273163e104a34bc6f30d2d1e9646288c707691e8e00f801d0ce62a743828a9e8cdb19b411643019bc60c046f242fd9bca0bf46f147a19bc62c1c6f245658aca08aa1cdc7ff07351e7e216879d92b2151442f479b953e256427647999a1e34923cbc959153d1ad652986b48f2b1ad455343af837a0eba3c9c4a509251e3e554866507691e3645288a902451e2e5548a4f0df51de60b2800d052200d43bc4785806a0ac21eac307099e0f523c1c1fd15be07d23c0c96f0bbe275218ac315153d1dfe1338305079d1de6090840300611dc62a1876f8d2614940a744e18d2613823b6ca9d127614c428c476b8b8224ec15747678d2611ba207c4d7081d0d3e7558ead083e0d3a388cd1b0e2234723b2c2b515f60aca1f0c44b07c11036225840c86cf170449a8367154d1d16212812513e21d123b1c38715691d867288ea3045a1d7e3908e928ebb01ec1fd432b95f60caa3adc57f024d0d6e2bc87b902450d661ad8aff06b11d3e3a78aa884db1f6c136875393ae2cec4e84751955229344b7874e80ff2a9c070855080fb01f403f440d8c0600dc206474f8a462cdc27c474d921e177c3a5c00306ea04921f0c28b07c11d26097819a8e8b000c093405b9552094c02d47418fae149a39ec12f07dd17ae3fe85ea8e7300dc1c5872a835728540d54733806e0492397cdcd1bda37bc25f8db90ab119262e386488d2b1e1c34a44178c42105a395c25308960ac2126c24d05711ca62a281ce8e4f0c1413585d28a97024c2a546e994160a2c21d44f382ce13ca360caa908960722359c09f18710abe1578b03056d1a360a2812683732a9c52981b88cb72a9c35985148aab196c2aa868c8cb72aa42aa8ea50b561ba432d459f8aaa196a25ac5550969056e0ad859e84571b040ad822a891f1554247433582b60cd22b7c2310add129e33584a682f708c4335816902f63762109c66b0425086e1188169043634ea10ec66b0439161e3358586838b08c40e24175846205d20b8c23102e108a60b4866b046208a471241c7846219ac0b481c68ab705a4118866b0ab507ce118816903e50c660b4866b04620c620fcc169046219ac0fc8dfe80e305a41188070860708c40b483028e4b05a4118821b1a690796118816903c9054e118816902a5027e1188169013d088e00582228ac708c433581690ac516be2aa85ae85b7155416d456d8aaa15b2251c5550945168e36085a28b431b042d0422d82b608b2117c15b1cae08ba391c6c11d051c863608e84827f04fc286415d84d60d520acc15902ba048238fc16302ca048238ec3771a4d1c4e54f80910a721062385caa108f614ac379870a8e231d243a281268e1f049c2ef87cf13a51a063ea86808e1b14545a285128d33293434c452f954214bc385cb3708350be66f182f91bc91ad649a86b48e13151450a885a8e0f059c0d941fb9546081c0fd470598a218a462747018bbe25bc1a646ff812e13640d946fb92de177c28146f98b861b1c09146ed9546057c11081fc8dd30e9c75946e18f82049a1c7ceab071e3ab236fc1690462054c273837c8dbb10e458a843a8dab170449446cd85c20b8c55a453580f601f41ed40d7953a035c56780da8a4314d4290814e8d9301d40df81a283ff08840ff46c79552293435fc7b90769002e1188cab0d7e002a360ce7d078239fa118cc73026631d20b4caa102d214cc11846bf82ea05c235ec45f08851aee2e5853f0c0d0e3e50089ff024d0e161c2838f15691ae62e5853f029d1a6e34d89d48d6f171c2e58122815302a405b81ea8c9b13cc05284ec8a5b2a74311852d0c9a189e59585188c4b18943138ab68c9b193454e41b9954e06e435ac58307b51ace59683648d63043408385148d5f2a7c093853b08311aae23084428d4f1f644ec469f9542282433482aa889b1134554426984d2090a1c6c38d128a2a9a28dc0b9016a146a34ec6ef0cea1b8a34dc105139918b6316862b156d19ee229867a8d3325bc52146619546088433046978dde049a34ac6f10dc91a3675285ab0cb612b67598eb505d23a6c74f445381c6033c0f5417f88a612b40a641579c5238f204fc157013e05fa345cdc11bad0dee71a837b1c6d1a267478e9e8d0f07c40e94685999e1c0c66846838942124a1d2ce35074a38da070c0e1019e144a073c36501ce0f6a340c7b50a4d19fe66786fd19a119f62a28a9e8cf710d4289467398a2313c08b811b0249141e28381228ce3049c13187cd11d519be7168e408cdb) (q (ReplayFast.packedGroup 6 0x139c0ba8a9d1846071466288d7119a33bc40c8e0d06fa125467f833719fa218c2548d13098634fc69c855703d20734253877d1b8212ac2ac848b1bda15747028e031c2e38642cd8e490aa90b8632d88b7153a01f410384d2810b29fc55180a11476234c4638005010a12cc575865b06ca2a742e082070d920f82042ca7f1546028451d88d3118e001424888d5010a04d40658d070b2902161458a7f15460014042859f005e049403c82e1070629fc551824b098a1fac1a3804d03ce0c242a642e184a60a2c15c82e105c6135426287dc810b0a2c002859f005e04943008079142e1fcc220816503ce138c04283090a11180634d86790c01124632d8365153a170410384908b2b36e43ac80a106ee338c67982230afa05dc2c3828b147e3b9475d8a7f154628ec6fd81011bca234c71b88c70496013411d8469153a308c65e86b31c9215bc0b88cc519de206467f8ceb1a26236c6938d3f1a7207a40e6877d1b8216342458e050b2a235c7068e190b36155470a8e031bda12ac2538557095232ac46848d7926a235a46aca3b118e154a38ac557094d124624883e08b3f094c145802707162a745508a1511c6167a1f0c125006e0f822cfc69b0a7f03c409140a1814220c451d88c70aa514ce2998aa08477112c1c5872b006a23d2050c7150202237c050823b0b3e04a4551824b0516112c47a423b918e1cd411d40a1953a02844908a9f0a7e2a82050ca3b153a16f447880a1153a246455088e481431cdc050459f91a6231c39b88b68aab234c71b8efb0132024419e8e9b1c5e39043de822f0b4a15542cf80431d6638f47518e290ebe388474587d111a923d6470806b81260c2403540a19252028428e48f18eea2a82477c121080608e42a648e984a60ae2472c53f153d238e2de88030ee12386271871f0871237e50a87cf1006150c430435f9552277c3a7435d86ba2b6c1af41018202043c3a9437f821e27ac1bf8625125e252c287423b84762aa246dccf306ee33ec3cc48d199c6236c35983a9197a233454e88d091b70df42738aa091ab277c3a948d3820604443a946db8f9e1b6a468cb4310d5233e04c8091026604c429185df1551232e228843a8f1b048c3c685268db71d4c08788cb142a2d5434d86db10b904ae097812a919b13a454f8c390e0a054a0dbc3af036d232e3a9810f142a1a6c36d88608d671acc274c4e9153d218e67e8d0f10c5231e07f810b0ea523062a2895d10cd22f64ac886691771df46ed47599a621d6469748b981260d5245bcaa708662d6428a48b582620672458c4e308811ffe553893106c91aee3ff86ba915f112c1dd8440823b04740e7460d82be1832456c07d00f614521adcaa70cb60d6c1f3475582ce1d540fa48ab93a62d3c4ea48a98bbe1994222468d84aa094c35a437586ea242434648979bc610b46f24895839a349469c45299bc614a46f2488d860a0482445c0431d1d1ad635a8aa6839b1c840e644a78e42129a0f4c72103d11616390858482ef1c840bb41c78e42071a2adc7210ab507e639081f891132a9c52983da8d1b1a34092425f84be090a2d5c38b154d155674d821f1d4615542d58e8f0b3e3a2c1d38eb2910f2a8c11081f4910b1f6c1338708910700ac0d7487d96b624a2197c959065d21e65298893148521d6234834690e71324710486f8966066a3ddc41d149e066a29ec53d0f7521b6228844b088921ae55186ed15be19823e3c8030f8d21a66f188811bc9218e1bb8d2489ef114422584f690b312740a648559006150c42d4853918222f41da4851939a2d744e7484f8a7a220442e43f987f23a6a424ceaf1d620e9c74585668e8b3aac75689f30e890a7e33b829e908b14f437986e484cb09945534843837a0682029c05307e521060a883a0907f1644276483d84221d6e0b381fc84cb1d6c13247f7954e23bc3fb434992f20d2241dc953068120e60e081bb156920de38c818490631c5c38c8122905f1bbc285476387221d8a3fac5db037a108a31fca9d0fea2c7c2fb46398c7218fc19e47219a8e08446a241718e4205c44168cc482e305c466e482d999e334457a8cbc861737ec6fc830b113e2a9a3a2ceab0e8a3ab2283c5c30a0d20ae55486690f8613dc413cb5d076918be3178635024d208e50b843690430f2c09f481f942e117c4ea420182ce0802130c261048519761e3865c807f2aa42918b470a0500f62bc84f0805f04941d78079007a00fc01780a6903333642738aa0902f272474d481382ce19f437241f783ee2a8a406caa7126e144a404c043100f38f471f84c91c42157a3fdcaa3040e100c1a844fd95421bbc33284fc8fef1f0432d47f5953a15fc31084128dc32aa452685df0df61d4433286e08fe7285c1a345718ae2341c68947e59552293c1da46a9942a0dca2d1ca7f06a107fe551815f03fd168605c80ab09d5047e55486f50de21aa4377826f024e27e408f415b82b6168a117c22f0b45084e11785a0839b073410941c5838a3372390c17119bd168e39085a2843f1c8474a421d843a19ac10f8dca8f9708746e3477d843a3712116ce53045916d62da8a9e8ba3174454f4211954208443be8a9c8097023c025477f802a1f2a3b3c2950242138c3bf46fb8df62aa237cc6f915511926447857b0c911c4e1e887e48d771a4c35d4681811e1c4a319c7f70d0112e62258632847b) (ReplayFast.packedGroup 6 0xea23accdf10f091bf62b0880885f738bc72042f590720bec17a41df812a022c13241d59a3634740ef81d486ff0dfc75746ad999e1bf466846678cce142a08fc5390dc902be35680af023d1616008800f0ef108762c2821c82ef05dc10e45878b0a161a16ac1770b0d07c616a81f08b2f1d642cb49178eb2386a3c2c7591c3105c60b8878483d334fc0f4476d99b61db228bc517154d240e4818a9c90cb25c44324915922a2a82409c917154d012e04a804a8eff00443bf44a78442204a1fcc3f91d3507ce0f984a692ef14e40e7491f80de066a431cc51189e001433947f38fe63ab22b1c563094d029e03c80a69033247c75547ff830206d2263cd25098d19b6717866c8aaf341c43142f585ea0eba272c2630bbe1394093421b953e024440c41cd8436073224dca9f082e1ffc20c437d86fa126a0f9c1f306ee155a4bac83110f125ce74f8eb31d5e19ae251848f0cd525b62c8831489cb1f443e084e482af055c11647dd9bde1f724b5c2c3057525a613b879c828b314462781450ce5247633d891d07c5259e190835c90d321a425344839d563ab419e8427084a120a002c0050c5d11ce68d84731a3925964ef87cf13ad1a0634081268be717cc22249638c460cf24b0c21f1d451476299851c90f7378c43d8de490d3136c2ab47259bc63794434872491cb1f54384472f93ce1892381c8e50a390de63ee87a10e5d0dc671a8e3706e20de455a410f821e1c0a4afcd3d03d1256e48e867a87f30fe41ff83ec82bb132c090823902b9255666c876c849b0b7c1264297852e253a4a8c839033d22e618988b8929f08e43bf8120929b37b43ee4145828a18ba4a5c1910bbd0b1e16282c707010bd617a883892930ea41be491f923e3ab24a3c37d19f9136e1be84a886eb38d471b837b06e90cb626d832c928b133c3d6455d8ab214a42ae49439b86375a1bac90f06e9250603e84d2927f38a4277cded0fba3852070ca9f0c42038427749399c520cd249bcd39039924b61be8cfd1a1d248e6118a9d153e30e438281f29243099c12147ad8f5a1a0a181c303094d247e21284270249245e3e18a4d01cd245637786650a0115ae2b5812090b308e4341473d841e0e4442c43199552128439e40c38ab21572060c0c301820ac20b4c169063238842648564921b1514354490b8cf20af2483c12f0a19241623c81268c7b378c31e8de4920714ac31185368c8714ec321885c87db0fb45544901832a049c29c84de91fb1f3c43b885c8867041c21942198432080c0fe48ab8cea27cc45548f993e2139247bc5b3153d23d6099844491e3256449448e5815a09ca46fc9350a39236e131857f07cd235633c81330a1923464af8951064919ae16d84db0cd5233e325812691170244357474b9c6a38dc1bd874b074906860d0850c834b2aa404780950cce1bea0d0c1a5034121be55487c102a921963dc87d50a4d21263fb8264908320e42ed4703820a1faa37ec6fd0e06049a0eccd1b03b2347240cc4170d0214e43ffcb2f09dd07e620b8272814b029405b86e483bb07740fc82728ab7156c2ae47f393d227bc55b47eb90c22c9c43247958f721e52392c877024d1c86447895312511a1e2b28169067e382a335c2d5065a1a1a2b5c23908f913a674d8e9f10910d162b5832c861724d4447822a84631194366422b8b66255c4944169861613a46718721045619ac0b48231068a392a36fcce309d21b7a2aec30b0ab905ee67184e90e4205ea10dc4e919c6086a2cbc30b0b2d0cde185833684530c2c2748ce30e4208a22adc4e919c6156a0f9c4e919c607ca18cc30b19c613a4390831880e313a4038430389d2338c181456389d2338c39241e589d2338c0f2415389d2054a04fc4e9013d0df6671837c8447338c111400b99c6002c6788d0487330c2c67184e90e42158a16ac39905a90cb61cc832c8fbb0c2c701478599c633ba3b6cce319d51d661858e048a37150442d45178a36098c09381070a2d18163ec89d6884319d44f088aa83f30e3415841c799c60c2c27481c70aba12540fc413b827606f4210860503611c7601b80d28db709541c0469b8f76196e526807b154d18062a283e3017507560ea8ab4898f131c0e6459f824a08cc12282b68b2b04bc4374555953e2564394439d873a00222a5c1410bb5130e3e187fe892b37343d044919a2a130a245c9c9137a09ea0eec2731642096a0ecc1dd03b2049223acd071a261c721f8c3c110810fb61f98aeb07e10dfe74f8e3d11150b8e3af8ea285c320044018122838b14cc158418987161e120aacaa913be13e2042c8d3118e28ec04287ff15420d7c12984b308960554099812f03120b844f883f3077a29fc53a8a79154607143fd84030a961c7a0e2c8d3038a2a7a170c7530f9d071654e89e513d616cc1bf86250ee61db20c4c9df141226820aac8c711a628ec04287ff15420d7c22584b304a604044698a150f9e11d40c483ec81432aa41298154810b231c042835f154102162258db919c60284679822306ee28ec6fd81011bca234c71b88c7013202443ac8a7f147e2a8c75d8ee5038a028446388d3147629fc5518085037a0b8446784b3033a01cc03e8d070b2907166e686db11be28543e7855308ea32f434d87531a0e03c42ef857d024605dc09a80cb0b0e22dc2c9825309660fb41f9812f077a2a8465582590476)))) (q (q (ReplayFast.packedGroup 6 0x18ae20b84630629045608a862b129526b64d68a9e94af1774370479389961e4a186c9e10cea0c320c7caa912de1efc0c7815502661eea4bbca9f0bbe252c4bb426784ce174a49bca9f012214ec522885c907724ec41d484392de259227dc13309f51dae23486e88d7b1e2410d464f8c9e2a7a355c2df05ca00ba098c131108514ce49b876a852b0a5433a82ff07e5146622586bc822f112c3554077822e01dc0694443889611a422142b585720e3415a41dd926e077215ac2b50a660e0428c4a5580f616543b3413f825e04fa528c09714972a7c3c485cd0cf92926170895310b5291e0a88436948b0f8c0e780b9024d28ee21783d1080607da518c25504a62aa42ef896f0a452676234843a90eb0a2c43a429988960a624c0c249124109d626582748fa72a7c2e6895907c510d654f8545086902ae093869701561b9a37dc22102f11a7e225899c89ef113427b469b954214c434f45438a721bcc128429593e62602105c295086d00c6059803500610536105814c872b048c3e9878c82c30e5400181608a0b28242a944e1934e3a6a157c167036902d64538953100628c44948a3109c2200c3ec89530b8202d44b78aa90896150c50a885b05160fc44f540b5954202d4041806d0cad053e37d8126816b29fc55185c11462138440187d912a629ac4538543142a053c42d88670a660a2c05a82e713d6180c1578451155209545508525153a081c51385df0e9e1414099869a93d7216c433814f05ce27aa2a9c553155128c604080830d6e2a7a270c08301022a7c35b84e1154128b60218a2b867e38f2513ca9f137a163c07584ea814f02340534a2584b2277a511c6390fe528861e58436943f0edc4834a1d8a8a28541414a19914611aa1aec7db0fb20d7249bc53304b5162e54e89350af226d22b9c5730b1613c2406c6b3126d1b2610386c880f312cc03c46df8dbe2a82158c80d04aa0ac2509caa70116025413188930a29268e04c80950c5e2a7a44fca9f0b66255c18a41c585160712303c171195605d218bcaa7113e0c5a2abc39b0c0d07760ee8a9c83cb07942ab4031802200c217bc1e505ed23a64d18aa090ef1da443b48a191d22aa23a0c9710e81077e04c81de8987130c553415986220562095c3bf025518ce450863282c3058471a49a193422a820b7c67902de1b9a328c8b30ca128462ef81270fa21d4a2facaa912de293c2fa4a0d84aa091c5538a4d07b5009e225802693ab112c22043f584aa091c1fa8aa691ab140c46a89d4941728141b74a0394261892500c44b11c127a64f48aa683c718843d341a183c607b40d0457f8afe2a724ffc71f086d27ee09186770dcd27e640289d2819f2a7c31080cf09d5175e1de87e084bf201422585d6848b091412f49f784221da427a49f580e6066a43bc2110dd91f3604c89ee82c338dc1bd81608df7199437d42a78f9a0a9c42e8877057127be54f8417024e163c27549eb8a660aca4f4c247064d01e603c819c84d3091c13449e795421da4348870a93cb2aa43348a4f0be1277e22583bb0bad1fa63f4812091d319a45278502821b112c47441038206043442e478f900a23c2154c78f055213e212bc65f04ad1136505844c93a7114421c496982a210e24a4c7f912d124de65e8aa11956139c4a447418f6e1d02460c6bb0fcb0a1c091452d953a24ec29646b5942a230217fca1510a10986122826085ef155c49b40579c7e010a01dc329064e015c09280190076014217ac1bd037e0bd417b82ff0249154e33487e488fb09e4091829d0aa50cae553889b0d6905661e8847c806305640184329954e0cac19449cf8cf206ba139ca9d0b0624d4139460782461adc303433184a60cc22abc6b30ade33144aa8556938326ac74d49bf953e177c4a5853b039d116622c843a8ac7341c2b147f38fe63aaa4dec95d0b1e23aa2a8c3c10776290a06ac0d50aa117fe553889d0bfd1426553854f0a122a7403e893507cd26ee039850889ab139c55041e1890a06ca0edc1e103b50fbe26a8aa882f305040bc405380a60fba4dbcaa90f820d7a4dac4170f4d26ce19b8598915315e43d348278dd21be2222caa90cca278422246119552184452b8826905722a4272460592e2181226aca6109a90bc655485df0a0621bc17844d595522824415439d89aa0e724d6c1cf07c6252a08cc3af023220e21f0c1bd037e0f82106cab5107208340cf482795521d3c4ee861089ef209c27b41db8a3e2ada0ebc1db03ae04924d1ccab1341185675d84a283ab0c040ea457f8c2a0eac2bf87a680830104755435386a623aa290c521024518465548611140e2aa43088a5d0769252e4ed89dd12951e6667d8799126d1cf6227873c934312242738954933f282c22043a3837a04c41d1499d87761102319c97d0c6507a669281e88d0f37c42cb422984521a1a4cdc4bf1b711ed61dd87e08f37022c1d2467d8cfa1e6a2ddc7b50b75266626782390925265e49a88f083ab075438a436192ba0d824cac7d912ba1c220e6cd070399264e2a283e28437023c10d422d9c7a08b24c8c9ad0dc5263e3e58dda870f0e1c41c456b87fa15aa2f5c5ed0bd6048a4c2c4a5060e0e7a3cbc5d10f2d23c62d988f0930717443cbc797125118163dc874083e329ac30241d383e2074a4c0c675139d22e626788b892f715e41ed462f98a218bc6274779813e) (q (ReplayFast.packedGroup 6 0xb5e511863b0c71041608282d688672174081843286bb0d74430c85d16aa2182407caa912de0a3440d880f04f901060208abd032227f254dca9b0e292bae17c893e8be72aa4530886f0bbe17ca574c2470ad516fe71085bf137638b2573ce210b3a1664716833f1c162b524ddc7cb1376245a55bc041157a2ada468c8d11359010e0218eab1d5a38f44f984270e952b966e6898f15c1156e6e18dd706d1070e4cd855a804334740e18d1a803f008400f889695c7022c04787248037026404d87248033006400d889695c31d644cd8ad4933f0a3c4cf49fd9d563ab4020838f13fa18b203bc07715392b7661c81f289831304249487994d621e256dc5591c292b266838ac895b3251c52c4ad7929a245a565c98f15952b566e0848e93ab36e445d89d5158e3702564c94715912b4e4a3837c891f25fc4ea4227878e089a196c32d1d76123a568c2550aa52b3e6988a7e959b36e426a81c6866312cc19840e182120384093486982ca2a8c53f46419a0e0ddc43446398c720cf432087f2959713443ac479986ee1e62564cd0f158f0ddc44a437986f2010a562c4c91c4238a249bcdc1126d1b3611981cb0d992b0e6e184aa9583057c551488d847209d2403ca15010e2a7c2a2808886f3201c1bc44bd8612223224cc4bd09321f7255fc5c112512af675589fd1d592aee34389bb0b2d2ae62448a8319590ede5548121076e072609781c89567139c3bc84da916b06f445a4a57997a295a54dc4d509b527563ac8785137712546eb451d889604343b285c10a392166267885892f70b7c54d4955942e1102262c093061226ea0e5c08d098a072c0d948a3954e228c4bd487d8f121a44480482d82ce1e240fa476d8b6624ec43e422b927608aa24fc3b308be0a2c4ea40a1826619a4554849f0141103617a840c891312244aa876d105a0ea21afcaa90f7e0d7a557c71509aa136a555c37d06ee225254bca9f18721c140384a0f9956027a0a4ca0f140a052247fcaa714c2145228dc06d05c2146a47dc2350949137626e86968a3f147c47f88fb024d129626684a48d371dd434d48b78752136a072c0e501da22da01ec5b9007920be0e18665105d29f633a8a7d0a150ffe4e983ff11952a4650a87d910cd296668383771a1e07a204fc09f12aa1db4416877894af2a94662876d150632b43bc48e9844623a250fc6df114a15c423a8aae9303228c52b47859be61e1248bcdf3122d165e6f985968f9737c448b45898f9616224bfc7cb1bb91df63be8588926f1df46ee46078c0e33fa459c6071a01002e303800a82e305c467f48a582e2340236fc171001512a636f84a88d671b7c67e44898d6612222b7c6b30add027e04f8488903b114450b84408f1b1e3409144f789ee2aa21e6c01507990a6e1e0829a8fab207401f408981121f52448c08f126d045e1d98116872b0b841ca458b8026287a0f2c5c70b1507360f281cc90ab25fc54847b38f662a8a00ec01d10a91ff62e388b28c0b293452c450585122602146c505155100c6146803081b7036c54e441388262a722ddc8910c0902f655386bb017a16ec09147418ffa22943a04a8182be08da474c571150105de61c809f0ade05c44748a9714fe34c40bb8aab12bd2ac64088340955f257c0bb4aad89c61f82540ca8102ed2aae6808474954b027c2b74a6d9a0e0ddc53649a1995605d40b88c39013e268454b8d0108ea161a54dc24f07012a660b88a97801634042b84267860a099a549c68315510f361e685ce85370ecc549829a83132c4c0c484e2952b285429e4a9381ee07c2548c677035520660a18818878b28544228195024d0c661e283188313094c0c44a8f8126153a004c4670011201e2b0880685df107452682ef092528ae319812280eb007c00c8207075e01d426946bf9062192208ac115064917d65548a610d7d0de67068aa70ac228aa025caa9149e25bc2fa8127168e012a1b4c3791299029e0df8369014d27a653f86ec894b12943eec3c7092515664a687dd092a15622d5c5ab13d12a360b2836c9517059c2114393954e01cc1c9481d9552197c3a787b702450d064ac83409023204440e885e88870a2c0af844295130f1c3c949a592da2a7a4c8c9a51321189e03d84108827189c2094a87900a265232cc45108962aa455087750cb11e4e1838792880b10140d74a8582ce1552288c5390a21187e2a2861e87eb09241fa8aa891e32d6c4784a83997a139c53b4a8188ea257a53ec1c303690666226819894f723cc4de429f853e11f2459c8b30ae51c6e38d82211545215600c801f005d203640684a88b93095c091452f95421494297458d8fb2285442a430f954e0c3c2e445898b12163424a8dda8e531ca454f46b58fb21ad23eac9590faa0b8442d43a98d660ea230fc95d0c3d29de662895487af3aac1d383d7155122a654e89350b7222a2121c28f048529ce50b8a46874712cc1d14a71852206224b8c12704ee220408640e981be03a418a475d80fa1d7246fc8df15390c7e54e8417063d1f2610b822515691afe55489710d7d1ece10384f48a330a2c28c478d8f921ecc3c64721926a1c82537c6f30a2129b66898d2694d31e1c3c88ab694cf0ff44c24a65954e0c1c252832894c714a44a64a5f99e60ddc181488b8116222a52ec80505161c2252dc93312560baa445c08f1115296620e865b064d) (ReplayFast.packedGroup 6 0x1c7c262809303da101c20084408263135c55484b308960ecc12983f3113624d43c78b0f0dba110426281ed07ee220a017c131005d00a653f80288c3f163c310861e913b1c140e3466b89b60ddc38a44e99d2222741d3821f1445128e19a8961074e2bc221fce911139102e747889d0ec225cc46843b98c82030a16dc32f1b7100a67068c230ade33cc0b885291a6223a423a895f157a0cdc5518029154e373467d8cbd153a2a8465584e707522aac5728e49153e30e438285630ab6385468383770386158436f833f0b361ef41178aa7067e0cd475d8e0d05b62a7c4ac85b30a8a102c3de822f154e0cfc19a89591d762a241dc85a7098a024c744844b07661f6452e86dd088207b4203440b90aa28544b78a6b0fb21084421840b14910b6e710855f0aca3a4444e83a7043e3acc251866b05b613a40e98a890689102e20b89a487731ef411787270e3e2a2419f8ebb066a169c744844b07661f8421f840b077110166e68c23153a030c0e184051b7125ce1d38eb292c704fc3f0483b9d76169c74784a5113a3a6c3b083a712e5070e6e681c3038d18063008a9e8ec30e9c3af45a79d1e22741d3875f0b4d12b654e8a9f0a8a16cc4ac80ce82c30cd4585402980522d0c0b08aa907aa2a9a1c9c69d08310586706856f19e605c429484751a62257c67d8cbd19560ea455084e715562b946e6898f11d22af419b8aa31d162a9c54e84ad1c9219046e1855b1c2a1d8472485b51552112c553825309663a2c7068dcd12a6229c41d8ebb1b720584554844b154e094c1d986c1025e2c44402839304b1058674d83f902c11d8671085bf067e167471482130f7a0cd475d81e287272afc0168392895b38342b78cf302e214a423a8d3112be33ec65e8cab07522a842738aab15ca37344c78aa711d22af419b8e8b162a3a6c3208dc30ab638542568e0d1b9a33cc2948cfb197a32ac1d48d311542139c5558b15154e19042ad8e151d3615bc0b8847512be2b944748abd066e3a2c5868e21067e167433782131c5208b417185a9162d12b66dc84ad1b723a6c554844b154e094c2598e8b1c1a373475d83f91c920582256ce210b7e2b9c19f8e29042608b417185a9162d058655c8eab1d5a109c17c81610186166c17d85610f561d821fcca6b0fb2285414ac29b05290ca66e08e8b1c422b9c2df833f1c521eac3de833503c500a653f8aa115522a9c1ea8963154639242738e0d0ade33cc0b885291a6223a423a895f157a0cdc7458aa9154e373467d8cbd153a00a44b18aa315522a742da8aa70966254c4538a9f0a8a0ca454f8aa31c922aa422584e7154e094c706856f19e605c42948d3111d211d44af8abd066e373467d8cbd07661b04655812f07522aac57286410ab638545438b108653215450a899514d61f6440282e110c204d42c884f111d60dac0818329060a1c7c3ef829b0b4227ba014ce21067e16643d58ebb00523a6c54f832f1b72341c1bb8d0f112a2b946e0866f1bae1ef453181e31d563ab419a89f3084e2baa014cebb154e0cfc7248aa90896094c2598e8b1c1a2a741d982e9161e32ac016802907520d9c54f8aab11e22b94402866f08820fe453141e39d1612b455440cf953e2a7406781e2895b3a3c44e84ad09460d1457681d28abb0cd402b837b0aba157a4b1ca7f1c1a15bc67981710a5211d42b88cbd19560ea467d8aa109ce0df41bb81e9043a2af419b8aa9154e3a2c54e8d3115562b9458a8e9b1c922c647248ebb114e254c3ec8a6b10aa285474d8d3109ce2aa45538e8b1c1a373467986410ab6385454f85450b660f545138a491572258c4d24b199c420cfc1ea859d0cde1eac3de82e30b52190458bce491d162aa46e6855b1c2a38a419a8e8f095a15b40e983451d76128a485c1b10e0e242a58acaa3154e13145874b119d762aa417483b31d16110436e83f902ca23ec55c41c98522096427181c8961f2aa422583b30e4e0edc38f829108712c361b08a9e95730cfc57b45298ade2ae20e5c529039600ca585c7bd045e087c4b085a78b5e3acc2d381d295f322cc23a4405865e30ea200c40108091d863b08af896130d140e94af98b522bc42d78eab1d5a074c2138af906892c1e6e08ae70b7e298a580c725018511662238458906f171c41b473380de23ba391c0d70e461cca57fc37b0a5106460c8812695fb32ac24445218d6e148257dc3750cdd1f2e0af8226897f1f2c25f89ba8f531a1c55d84bf897e1ea257cc16115952bde2cd82fb14c52bd67148ae309dd2bce655809e95e316a451148d18b5e2342577c34503a52bb616d85a90ebe0ba474d4acb866a128c74784ac8ffb3a3c3fe4abd9b9a164c4cd877c94c71eac3de85a505c6288e2d78eb311a3074c2d3c4a30689159e2b38eb0843f087c2d3489d843e3a923afc75f0b4d1ff63af8ea48dbf38bc721459d9c5a1672328ce2d1c8515f636f857c8447088c2be45718dbe15c2005c00b0ae116e611185708b5f3b942d7456d9dca15b21a2cee5068913c603e84f08b17234454f44f7889613da28dc5b90ca10f36040851a81130c441e64087810e022228cc3b30a310ee6007858a807b227401e431986322aa2144c7190ff904fe1dc813e84cf0a241334031801a00c230bc1510c2d27f65658ae48d671224359483f866e166a31dca631c2918e654f8957107d052e019814b0c79))) (q (ReplayFast.packedGroup 6 0x341c67981030e290236554808d0776128454e8aa1153e0b4c014828b080a1f7a046ca9d153e0cbc2b78cf302e214a423a857119f6296410e8d071a1e2a745508a9f06ee2a9c04684c91d36382c7458aa9005236e4268877d066e392449a85b314fe29e453a8ebb0c7e34c444a810315aa370438a84ab129a385457b833d0e8a0b5c48181bf0f4e08444a0408d87be00a453f8a9d153e382c2b78cf302e214a423a8d3112be23a467d8d071a1e0ddc44a8589066e388465e8cab02060ea438a8dc312fe123c2ce8ebb15521344145808d09420eec20287de811b370c724808d05b5101655483bb10d2058c4cc43df94fe2a8a080c7d1020223e2046ce0b154e33cc046894d0956135432040c399e6030c00f8019112e07641ef4103997a040a1fbc21112050fce6118a9d153e30e444e43df8f46071a1eccc23152e2a721ccc0c319e61354335435b99e60084557408d9d363884745808d15510c8e46d8126850737344af88bb15c2008444a402994fe00a212bc37703d108a64db84de83c7070c2af4103954232ac27388b6811b16fc70a8e290119019e2ad8e14808728541418a2a805300a444d8043149a019c54e89350206077c3fb86ad184615bc67981710a5234c4474847512be2af4705833719f6341c6878377112a2b94264859b12a63aec7248dcd197a2a8465588e30d2e0ea4320855b1c2a0bec3de822f153e30e42a28705065e16cc3c781c31b7215840f18a3f04520c8a0f1c4c9066a0ddc6838cf3197a128c20584e91d363a240b484d70276078c00f8019151508a62bc87f08207019c7058c230ade33cc0b8852908ea34c44af8cfb1a0e343c1bb889515ca23a455e83371c4216746e6898f1d7600a454e8935113639240218a4d197a2a8465584e711c60ea43208dc30ab638542df8e290f7a08bc54f8c39095a1514382832f12b216cc0e18db90abe015c11484e9147e285412b832306b622a42a38103071317f41c942299c4237342b28aff04510d7650a869c864717642e4432182c628820f1c3b3089628544b486e4827f058c09f41b78af203820cec301003e00643e4842a811b1eac3de82e30b52298c2d78eab1d5a074c21389f3068a1d2c5654043811a2854014856f19e605c42948d3111d211d44af8abd00ce382c19b8aa31b9a33ec65e8aa11956139c1d48aab131e2b940ce8545010e19046e18dd706d2385454e8ebb11362aa4724899714ea29e4402804309420eec1cf81e30fbd010e54e88e31d363a2c02184c910aa2bdc09182d71151067665e8cab075234c455084e719e619042948cfb1556370c6e68dd706d20ddc6838c3b00ce382c2b7817108ea257c572898f153a238c0468e9b005224d455488e9157a0cdc5518e4908963aec0db84a10776201c1cf831106261c7c3f08137033a0c620dbce151d16308c54e804309920bec57b81611d563ab42b089f313e206da0f1c31106261c7a0dbc48d038506760918255145e228a046caa9076600a454e8935113615bc67981710a5234c4474847512be2af40338e0b066e2a8c6e68cfb197a2a8465584e707522aac5728a9f0a8a1c142d989591d76341c32083771b86375c1b48e1509ae04ec225878f0dba25a450a816502c60234724840510b2158436f816108f21d2a0b7c167121905863de8e8b0b360cd410981e280873a2c5548e210b7e167471487bd0f56298c02181e2826329ec392408d8a8a007c00c82f9112e0ebc07a808d0e0d019e550813102de25bc0148a4d142a2a7449a88e30bb22a7c25685450b660f641f98dcd184615bc67981710a5211d4698895f19f600a4098816f1a0e343c1bb8895131e23a455e87a9067e139c65e8a9d153e1c1461c80710c82156c25f859b126a226c3c78545095a3aec1d3896f142a3a6c1ea8e49065e36e4033815108f232ac3928acd1c2e0bec1cc816080cf12cc2ec88e3142a1f7c1a383df00ce008c271813513ea195c091821108f21c2c0db4067889612cc3b2872b07120c8c18d8321116a06740df82f5085a019c1ae43f3953a2a7c2d989590a8a00a449a84ad02de25bc5268a1507e63734611856f19e605c429484751a62257c67d8029026205bc6838d0f06ee22544c784e7197a2a7454f8705187201c4320855b097e0cfc65581c31c2e0bec4748abd0f52166c49a84ad1d760e9c4b78a151d360f54724832f161636e419a8e2907323884210872487e726dc1c98167105a27dc0a8870b12090f664db869707b2023c0f2865713f50f66526896f136e2a742ef81270dc21d3c33a8a07140a2324380836f0f4d06de33b870e82df2aa454e802902622a841ea84e704a6112c2598e8b142a0cfc611856f19e605c42948d3111d211d44af8abd1b9a33ec65e8a9f1872151438280710c822aac2ad898f0f52226c49a84ad0b661e3c75d8e49065e36e453a8a7907b23aac75682d7067a1d1403c84250aaa000c379808d0fbe25a40b3816f036d0f666e6898f097e3a6c57b8b071c2e0fe458040799d561d141ec81bf00f104c619f8c230ade33cc0b885291a6223a423a895f157a2a8c0148dcd19f632f454e8a890e4e2a7c61c870500e20ddc098889b126a1e3c75d8aa11956139c2568aab0ac6263c3d4855b097e166c68381c31c2e0bec724832f1b720fcc3de822f067e34c4679845108963a242d3833507322b8c37043f38dba) (q (ReplayFast.packedGroup 6 0x28622adce0b154e0cd43cd85599b9a1572219c7cf086507e654e810903f1065623c8b250329054e0a98af3159234c453f454795862b6c7144523953a1dd4481451b95ae266c22b451989de266c56d410f867e123207fc10f08e2148c07f87ea864f0c9c54e425795a6095a0bdc1cd0ac6370c0bd43298a560ca228aceb50c2913a6759856c89bb3acc30a44c19d223a7a25fce8f0ad112d66e1897e89573aec2d744a99d7612d2251c6870b39125e2cb859c866f0cdc2ce44918d0e1662247c5970b3112362cb859a88f71acc2484465928e124222bc559122d0f864a68e1680a7014c1f042b18e1a0ac20b0c45f02c1110e38c851a81130044044442b843a2af2213c95f11d22af21faca7f15810f7e1ef8a9c852f04841fa829686470c8c5534425954e298444c8794880b1ee447f43f989aa07ca1caca370e321c5c41887b907290e6654e870518460e621f6c71f0a310ac61588514865314e419443df8a4a191a1dfc6f10dea13721dbc6fb00510b6e16d8ad48733071c16d431f8a560c7a101ca9d0eea14c449d8202871b25bc3f1437d9c420cfc337436998462a7454f8c390e0a12a21b3c33f04590d3e179827910f10ce6535896f149a224c19c43438436233a194c62305ce29ba0ebc01f03ad0c9e2c188de861f1dd4334823e861308842a542e58fb219d453582fe82af388419f815685bf0e9c55442d783ce1ef2167c49709810a6e2da85b10cc1086634d8aa084072a742bb82ce83eb158451641e7867e0bea0e5ca9f12ae192a0c6c4d90699058650b842080e70f041784023882e27b40b0401d953a2a7c039801d00462aa453f893511362a8c3c782de80e7008c54f8a9d003a2a9c55483b308c2112c259844106522014184807306ce23c209cca9d0b621da4481410b84322a8a016c2210271008e54e8023126a2a7c2d9801d155200b453f8aa302be226c3c7844b13d208442fb8aa112060cf41698dcd05ca36e41bb8d3119e630e45798cfb1a0e343c44a8dc11bae15bc03c82d502e211d44af877d11761ea41048203044210ec23383bb1d76392474d8e8b031a2a7c54e8023126a23c44018aa9003a25641698a7f1546057c44d878f0896187401683c10b661f64535829b03e229ec4f482110c86049c338810b0b220a7a0c6c1cb03cd0586397841680472a9c19f8e0d184615bc679807905ca36e453f8d3105aa05c400e8a9d153e1c145538c3915e611d44af877d066e33ec55482d31b9a0b5c75d802d1c923a6c7458d0706ee343c44a8dc115aa32ac6eb88cd09521c541b48e1505f62ae40b083df00461582016ca9f003a2aa454e802d126a226c3c785e2805b2a7454f85b312b2007453f8aa9154e1b04551815f154608840978aa704a612cc5ad89e90fc2097c0fa818d157e00b419342d795522a9c12982d713be0c3c402838d11e1075e00c81d700650ca6554844b0e4e0edc23083b305221102172ca9d065e2a7a16fc15f022d0b5e554844b063228920bfc20902fd0b4e53f8ac110e9093e714801909dd079e4a68b0682870eec22141019a0e0ddc08184c6811b188c379851080f305c42b8405b95f61ef2029c44b0516093c16f82b8804700641cc401d955200a42db8cf30a5233ec65e8a9d06ee2a8454f805b00460074197402389ce0df42638d0709b5007654e808d153e00740118ebb0ade33cc0b8852908ea15c46dc85871542139c67d8cbd1552016c1be82570efa0eec7248e9b1d1637044bf8abb00a61da43bd8d31020226ec53c80791b72139c1bb8cf3197a385c655842a80a7014c53f8d3080a72a740148aa9011a2a7c2d9801d16260a2c029856f19e605c429484750ae236e42c38aa109ce33ec65e805b06fa095c3be8dc112fe2aec0118ebb04a60eec7248e9b09663a2c08089bb1572385470689350616240c31f8957114e29ac42a83f90ce216441704079957201e416b858f113d008e2b78cf302e214a423a85711b72161c54e8029011a101455084e719f632f4554801d077e016c1be82570efa094c1458b1307762a7c2d98e491d363a2c53f8d31155637044bf8abb1d76040458383df00a6009c1728cab00461d92080cdb91b8200a4268894d05a612aa02dccab0751014e1298eab1d5a01e421389f113e6022c0a1401d953a2a7c1978029011a101455484b30516112c360812f00a6084400e817f00b60e0c3ef844102ca119422b883909a601cc3b3405395520234360813304a6112c1f684b300a61014014828b12aa2a744b48cab153e16cc23d8343065229ac08082370882079c2328457003a1aac0bf805b0a3a0e0c03e89508653308c2b78cf302e214a423a85711b72161c54e8029011a2a842738cfb197a0ea41be82570efa2b3c5558dc112fe2aec2688a9f0e0a0ddc7248aa907aa30e42b184ab129a10ac6dc8dc112fe385c75d83288687023401484051552112c12584c50e3e0e82011cdb91b8225fc1c18a9d15421da46988aa9042205fc26887051c9212cc7458cf318460f5461c8563095625341a180230ece01cc208819f0376123420f834f0f921092246cebb160d1096232839c86870d0c0b284248857341c1f94425898a1d9a080c8ab0286234c46381008287049c20b814304660ad2017c211005d102e348815103e9101e2c78314880b29fc55143df903201e2046caa9011a16dc01442d386ee) (ReplayFast.packedGroup 6 0x8841848a9e861f00245548aa1031a2a7a184ca9d11c600241438a4f12de28542a28087024620c42218577037309ec18786fe831b2a744718287149e25bc50a8545010e048c41884430aee09ec04b830f09b2242a0b5c7ab07bd045e2d281b8807b2a7c212844b1c162a9c6e680091c42308c2b78a9d022e15145538a15153a160c5298935113616cc53c80870f1e04242898a7515421dd414388e30ab61e9c1df81231062198c33a8023007a157411f86e3012e0c2430c8a810319045e679802902e2057c49a889b0f1e045c22c843b1d3605ac2338ccf14fe34c4724832f187236e45798d0714da109c1bb89e90caa257c0858209112a0a0c45d8cab06e2123c46686410631109654f8aa7153a2a842128029126a226c2d9878f0c7e04e60af8aa9149a25bc4db8a9d10ee240c37081270bbe2cdc46583ff0cea063409c422d866e38a433787ab066a08b42354425954e00245548a4d12de2a844db8a9d0b06238c49a84250b6620c42ad87a714ea09ec50581a488d71ff40c043df8b4a0df40dcc4ab0f7a06e40e942e9953a24d42cb42df89ba13a4584418184be060474d82e905bd0dbe33787bd1272097a19dc33504bd0c9e00b85d6843f0a045344181843e060218cce0b00ce38a436f87bd02b6064c12fc9610b5212ac0e9834509ba14542d786888483373445d868b15ca125c3d585a50956074c1a284dd05c616b43de41b988260d120c9ce0b00ce38a42ac418189561374577413d9d5e16bc2b340d581aa0eec250839f0626112c1e1871f0741035653f8aa2801300241dd813d00120eec06a825f11362a744cb8a9e827b261455340d5954200241dd80d5130a2a9a06ac89b153a24d422583bb09420f541cf8a7f06260c44551871f11ee28fc519896307421ed401489070b0614b43ba81b90cf21e9c38180d50e020c6204ec857109a24a2004c00914fe2a8a004c56f153a2a7c61c8af3114a11d42be83771a0e0024679865503d208746558369098e1624710809d1c1a2a9c19f89b3060e3a245548e4905b61eac1be87bd10760cd40a08e28813b02745508a9d126a2a7c2d9863f155221dc48185df02be133c4b78a4d11361b844db878f166e232c093813984421a5c0b98a7c813b15bc54e8a9f18722bcc45284750afa0ddc683800919e619540f4821d15523a24710880d098e162404e8307067e39240c0809d155225bc5448aa1099e29344db8a9d153e16cc49a863f0d2e285409c81510279060670689b305b61eac1be87bd10760cd47148141865e36e4282871514fe34c204ec09d07822a7c5508aa7153a16cc49a863f099e2aa452689b70d2e05040a88138828328545508aa7013a0f045548a4d136e0f1c267813d953a2a7c2d989350c7e1a5c4ac85d90a8a04e409e865707261b2c1088a19120628d43c0413d953a2a7c2d989590a8a04e41c986910eb502760048aa1154e2aa45268a9f00522a742d989350c7e133c4b789b70d2e02740a88139953a2a7c2d989590a8a285425384790c561b9a04ecaa912de26dc54e85b3126a18fc145882313a6111417881e5120604e410881fd02ce240432b86a10d8d002654e8a9f099e2a841208a7f02be0884376810b0ffe08240c981810cf204f40a08619012e024c12c836f14ce110c094845900122aa45278669153a1dd42d9893512060c9c31f80730f16201c2db86a50a0d0026532809d067600221b7c15f155219a454e87750b662a9c49a8a61120609cc31f85df07be0f042b2834d140e28141b743df887225bc4364241953e2a840c28c230ade2a743828c3915e6229423a857d197a0f642738ad9043a0ddc683892d14fe34c444a85891c420cfc4c282411c1a26cc1838e891552392419782db0f5636e41be87bd10760cd47148505195607ca120caa912de19a41208522830b2aa43348a9d0eea16cc553893514c2240c13983270c7e177c0c283c104820bc420b8697140e281435286750cce06543a18a02830b2a9c54e85b3126a18fc55487751206177c5308583113607e43c786ef0cea199c396818502a2065440e84fc830b19d454e89350f1e16cc1ef877504e62aa40e889d3142e11142f6818508d617ec15e40739552057c3b58073096d14b654e88e30b79104e17184dc865325a40ca42b5953a2a7c2d9828b0eea023c048852b0de60ca431185390a5a104c32c82b5127a24bc12a85530e9e28144ee8a69083209444c889111226149c32b425b953a14ac12d45bd900e1f922dbc8071061148e54e8583126a28543ba8a9f095a16cc15685230ab617cc35281948b5f0e9c745400b8016078e57e88b280af015c01081e28b5b19bc3288e351c6e0dec714890f0c75075656b82fd03a9096e311825a8b4f2b4c56341d9803e00640ec41d595ae07542b6459d9c420cfc24784d109210d9e2b081e706cd0236295808c8ab3382c2ac45478a7226421adc7bd0ca20d6c2a3459b81161f32202c405154d15f668383770af916662dd81228b1b254c2c645978b7a0f7a247cdcd091e12442c3c99b0d1515b66e689430a3515a63118329056915965548669153a1dd4281861b0bbe14ac20943f99a0e0fe428d4563953e188420341db8e8e076a282cac315b50f0e1e183110a09156e54e85b3136912362468873092d15662ad80950ab1019e6e680668abf151425389cf0dcd157654e85ad0e32))))) (q (q (q (ReplayFast.packedGroup 6 0x139c3bc892c83bf29fc43541d98f7a033e3d580ce83af0bec56286de822f3a6c19e83a5022d07363de837b067506de03881b682d738844d98ad502d5072674d89c109721b720c2c33f1c4236e40c241bb84ee22f20dbc4d509b50636527838c830b26cc141816a822f19bc08b41098d6e0d0206ac0d5154e2a7449a8009111e294c0ef85830212008e0048a9d126a160c54f85b315420ba434b855b0f4e0d3c33a86630e5a29d453c80230a15035654f818d154203540c2418d953a002454f85b312ae158c5538935111e1e3c2c187d9142a15144308aa10eea061428b844b07760ca20c0c67513c21bbc333417f82ce086a0bcc10f02f1053e5508aa900122a742b182ab0a56053a0bcc7ab09de0b5c0674173874e033a0abc0b514a60e541c6415387761f7a0a0ca9d153e1c146118c39039a14146838302827326344c3850082570f0422040fd8e3e07da067c2e30ebe0b7a004c00914fe2a8a053c50506dd00f656a83370f56169425581d3068a13741ad82e2801329fc004803d05a6033a004ca9d007a029c550800902563a2c19f8e2101fa38346988c230a5215bc54f8a1f197a078c53683d909ce2b64564858913660ddc683870518721344655892303e612d43ac837d042639240a087bd1c520cd43fe81808257033c01e8aa10012029c24f8e9b067e388407e8e0d1a62308c294856f153e287c65e81e314da0f642738ad9159216244d983771a0e2a743828c3909a232ac0f984b502e61d6471481e702ae08bc12f8e49066903f654e803d014e2a7c2d98705197a0f6461c8c2303c614a40678253067e34c4225828b09a20024710856f126a341c5368a1f093e0ddc4af8e9b154232ac27381f3159212d42c4859d1c920cbc6dc8ac315ae0df43de822f04be0cd471483e1073233cc2c187750c8e14743e282bf05820c6c4b340a7819e00f41698a15154e033c01e8a9d153e1514053801d0b06294c5508775126a226c4ac85b314f229d419582730212127c0fc8393004611e433a855d01fa195a053ca9f142a2a9c067803d153a29345508935113617644ac85b311c612b424f812b02ce054c20586570272029c4c14153953a238c55385d912de151450a84790272048c33b853d0e1d04e654e8aa7126a29340f287c1114504ae54f8545154e2a74354835d111606dc09140cf819e29fa039ca9d0b662aa41458a4d00e5033e0678aa9044200f40a98aa102561b443628d3118462a7461c8af30ade287c4528a6d12be139c0048cab119a2b242c4833f08d2057c1d38e890516134471086ed0dd20e7443b820902da106c334853119e636e432089371586167456b837d042605e454e8a9f0b6604e20bcce0d15b6055c724818c82572a7c2a28a1512b22a742d9896f07c619f4095888b0c26118c2ef81790c3220bc3874153953a2a7c0678aa9007a0a2c5538a4d154216cc039c9350c7e01cc43b8902819f033c53f412b89b2135c09540cf9a6232f41ec856f18722bcc452803d1c42341c5368a1f06ee257c0a9833f019e383455084e7159216244d9833f197a2a7454f870518722aa41d38e8909a200247108c23195607cc25a875906fa084c0b98e2902ae1d7c25581d3068a13743fe8e49066905ce6558cbd153a2a7c3828c39184614142778db902f60864679412b942a210c54f8959153a16cc2a283e3111604aa067ca9f12b22a742d98545142a2aa44b78a4d126a17640674153953e151450a8aa912de2a745538a4d0b66256449a85d9019f2a844db8393019e059c34b815308f20e5c0f281270cee0b842904153953a24d40a8865703fa07942bc8211088a1a94156412b8f0219d420c40a7908e0c3203cc1d9153500f654e800915422a7c53f8d31184615bc0538cf302e230e45798475003a139c01483a700f200f419f8dcd1c42341c1bb865503d210ac65588cd06d2131c4c7848f02fe1904095856d06fa05cc225802902be0edc23083b30126054a0b9ce9b02e638340338e2902ae08bc2d284ab03a60d1426e89611c920cd20bfce89184615bc0538cf300f205c461c8a9d153e2bcc23a8d070caa0ddc0f4842b1c4200f419f8dcd19560da4263898f091e23344ac8009003a2a8427383a71a6219042b6837d042605fc2b78cf300f205c461c8a9d153e2bcc23a8d070caa0ddc0f4842b1c420cfc6e6898f091e3a242b6837d042616cc014815f003a0e9c00483b7012e0c543118621037638340338e2902ae1d7c25581d3068a13743fe8e49066905fe74d85a50956074c1a284dd05c639243de417384422a740af893511361e3c0bf834708b205cc23388410bb60e0c19782f5021904e609c8935095906ee54e896f126a226c52682f10f1e0ffa0c6c2210ebe12ac0e9834509ba0b8c3fe8e9b066a152c71481bb03ae13ba053caa1014d054e12c843c814f00241438a9d11c61dd4273803d061e094c225833f142a37347108c230ade2a7c61c87050a8a16cc53f8af3010e34c44528a99024604d41448443040615dc23a80971b72096c4af88bb067a10ac0c6802d025608840bc825906123a6c0ee8e8b0c52029c44b84911956054c3458ad706fa084c2d284ab03a60d1426e82e31c921ef20c6ca9d050e238c50a8a9f0a8a021c09185770406110c09a89590eea112c0c681c9153a2a7c2d98253089614740ee88fd07110c3e5548aa1061e) (q (ReplayFast.packedGroup 6 0x11e405e808b01320e9419480a6817b382c71083370f56077c65e8e9b154e045c04883290a0a2b0c714825b05be07343a240ad913629ac05a87d9152225d429382e70db502ae5538a9f009202ac55482870bb202b405a80ba815b2a9c54f804901562aa43348a5312de08f40ef82870bb21adc50a8a790a8a0a2c26780bd108e0b8409a88370512025c34b82070abe05441b681fd06a20c340b380b3024e15541fe8631015a0e844fc84ff10da1ddc2c540bd899e077c1438aa71552176435b896f142a29e41f7866912b21514145889b14a624a453a8a3f146624ac05e8aa90cd22a9c529896f047a0a1c2ec86b7142a29e44ac85451136059c30982bd135a0dc433c88a10ea2137c0d888c30d4608fa05ec78302a205940b18695064a184425c826d04aa15ac1c082c1117102ee35f812281570a2c44d844b077622bc1d082c9058a0b34143810902ca0cec1c088e104aa04d445c80b508f901260ef8e4902ee34c454f80ab01761c6414485c7154e192455485ff1b7202f4024880514a619a474489590a8a373444d8a1514f225bc34c8281047a29d434b818b0f0e18f461c859314ae2be44af80ff0482072440b81048317077c50a835d057a049c4e28890820b05441cb40ff9a6207e2024c0bb153e2a9c1038837012e04d4267804903be2a9c05d8719015615ec54f84cf106e025c2e3828912b2059c07f404989ea06cc02480b304720ff40c5849281ff2aa4334854514a628544b7835d057a08f409386790d2e240444881b11322076c11f40bd81562aa405d8a9f154e1c644ac889b017a03fc38489c70d3103fe05e81771a62077c5538a9f0a522be44af8abd0176256453c8a7501562aa42ff8db90e3219243348e890a8a294c7248e9b142a09f44b7824101fe11cc1878894817b2a7c55380bb14a602ac5548207106e025c2e38289026a19a44ac81df0a8a28e426781050d2e03a40b3846309ea07f402480b302a21c7c05e823907fa0e5c4428243103a2b420edc6a3114103a613e835d148902ee05d828705c102ee0ef8e491a622a7c0558aa7113614a40bb8af912be2af407480bb12b2239432b40bb94a62aa405d85f91b72022c04c87111d1215141438a1514f2265434a81db1d36090418788948177077c05d8a9e81d302ac54f8aa7050616045548959147219a40ef85451136294c1438a1514f2239435b8657024629d451f89290d2a1ae4495832501d2182c39d4283953e077c05d40bd851e096403788ee8177256419988e50cad02ae54f895903be2a9c44d8a531a6205dc225837b0176059c3c88787017a04d438c8837051215ec32480970bfa30e46288a5715f2257c55e80ab100a1fe450a8283089628542a284cf0f06118c38f839704920e5434b42838ff220144ac854508f2246421983db0d2e049c12a83970702213c4e28382815734c465e8a5715f2257c2e38135089625642a284e7154e226c72489971252309453a892b126201c46dc8ac905d602ac207878304b21c7c50a824910be0e043588881120902ae2a28aa71d36285423c870904fa1fcc1b787cf01563a2c4e28698817b02f414382e0817b0a1c1c681771a62077c65e8aa711362a7c4cb8c250a522be44af8abd071202640458711012a0e9405d87870f220dec68384e71c16392405e8db919560c3c1948895050620fc0ed8e9b132a0c621cac8fd07010bae1dd87830e3e221419d41db8132256444d8a1511ca1c2435b89cb138e26bc53a8929072e24ac37a83bf03b60baa1c6c0bb02ce1e0c0b281630776133c11c868287130dec54f81df06650c66710831886770c441248242866725642a28287142a11e4170808710b6148419940bb86f62a7c4ac81df0a8a2a9c529833b051215ec05d433b83be2a7c1bd833a817728541e280bb123210ca19dc54512b22a9c5298287142a0b8419d437b82a20dec0b3878286f72a7c553837b0e3215ec144813503be2cf434781510a8a0e240a883bb0f6a074450b82bd0cf2241a1c4c44b12b21514553889b14a62854084835d057a0e2440289190fbe10cc4448551024e09544e2884f07010e2650a89590a8a1c242048383937209ea1bdc68f153e256432b82e111c904163e08471020a1d3a1bac1510d26209a1b8c9590a8a114c0f18435080a1ada120ce0b154e38841208eab13c63ab21b7cdcd1176382c5538ae50d16016a1b4c287100e02d4091413d887e13042d485150952074c09e832c86b72a846558ab2869f2a7c35a8545020e291208fc6f3023d01263c18049035d07e668381f9158d0d0618983b08677180405d892512b5093e7108e0b154e19bc328824f06e90cae0b38392865334c454f862f15b90c3e683830e86370e9c26e430f987207e2184ca9f0a8a25644028a5d0f3a1f3c52243038a720af202dc05b15c6096a17dce0b15aa1a2c16fce0b154e19bc3288af507490b563bc85a683c72a7c4ac8992801734c400582d503c611d44af877d1a0e0ea4564893715aa09dc0f98c3884ef2b0c282810f04ed0b5e14488c08417117c10542ad929625b202dc48d1c42096c067801900b504264988633021109de16b80ce817b294c2c08289017909ce52b865484b7388456b84a3019e1ef41be86511c1624fa115ce21067e24e210fc831043d086611582f30735080e65e8aa11956139c1d484da83f3295c65e8aa11956) (ReplayFast.packedGroup 6 0x414535808512ae034421881610f06059c0058c250b660d0a005c01b12de077c65e8e4900920a2c65581751542139c53b8a9f020a3a6c0c68a4f14d6021403580c50e3204340c48e89071609340a28db9074e002c706815681a306340268001106202d2062c1051d360124550801b1a62077c65e8cab02ea139c53b8af912be2a7c61c81f902ee16244b783a70cd2293c6838287051613441c58e49018a25bc53c8a75149e2a7c4ab804900360a2c03582670e3e10e43c184b902ce276c4ee810912ee174410381f6818b0cfc03582670e3e07443ef843913a63a2427b84b9034a279453c82550c5e00fc6dc893702d6096c5ad8a751c1a2b0c2fa87a503e61adc04e8959058a30944d682b7018a0344100410d8e822302084ca9f14f229d44ab858f0c5a0c542e8820703ed04160248aa100362a7c145845f064204141e4840312de293c0ef806b022e0484026882d0b0a062c25c8549134e0af2082c45f022e0742043c52b0cb10096706800a8037009400d80b101660ff44c28048803705dc69881df1542139c65e8cab02ea29dc459802518721de4232895f157a2a7c4ac85450ba237340248e4903f2263c082859d02122aa47448a15010e203c1d3896f1b721a2c00d81df004a2a7c2a28a15010e012455081091552293c56f85d1022e07f40868a9f12b21c5c38c81fd0cae0b840b38600821b059c24582bc80373a6c067825b14ea1ef46f18de5003e006c43d837d10fe05141fc8c2511c6087c1c94109804a2a7c4ac81df0a8a02cc2e880b1154201241c5844b09c60a1c50a8109153e201414780ad0e3e059c3c14109940225a4182819516b60f3c0d987db110a0434170884f11fa0a240934105953e15140828aa90b1a28540438831031904160ef8025153e02cc0588aa100920e2c129844b09c604144b48a150fbe045c0ad4105817a2a7a012c049020a01ac1038a6703ee00942c2410582560414554896f074e2a843348a4f1d1205dc69881df197a32ac0ba84e714ee2be44af8abd061e341c50a82871d3601240848dcd1c922a7c61c854512b2021c0fc880f0d6e263c6dc81850d16383412d823d00b6007c2b6814503e61ecc1958c24820b2a840828049153e112c03581df142a0a1c1c5854512b2021c35b8b5b0366043411d818911fa0c141e789690fb622140ca886105c20a244b841b392b22ac20c5c96f136212e2095c049022e081c0fb410982122aa4225810503be04ac50a81510092094c550838b031604ac08b804883172a7c0adc7d90b1a21544a988a70a8a065404386b7054e292443088310ae625c2095c1091552041402487df077a2a7c1b0823a82130124095820715422a7c27a816702b6062c5508a9f0a8a254c22981170211062e3f883688213201c084415b8e320da2095c20706a1045e03587270e3d042654f895310aa25bc53587d914f20da435b8a75055a1d4a082c28f020a1c7c0358048820b081c2d140ad92b2151447287090f9e02b205ec805132902b635b80e88097285c3e3403f851a1edc40d8a4f0cd20b5c1af828d14ea00fc02586971052252c288404980922a82055c0b101662ab202ace0b0eb2015455340a79c162a9c2b086df0f7a056c404825e80ab1234277825b019e1324336404980922a7c5538a530156029c33480bd109620044018831015a01542288105014e25ba082c86d04f6249c40088031062077c2a2828713520b8415e898102ce081c54a815103f9015655380490156029c05e8801100620c454f828b14a625bc13d84d912321fe4553889b050e055c1708135106e15ec04b888904aa0b1c1c08441009a0afc160805506a902b63fc828b089602b40b2828705c204d4271871f0882092416340ff8d2e049c07b8196817b029c33480ab153e25640ef854500922a9c44d8a53050e28540848a790bb225bc35b89290daa29d449580ff0516112c056815102ca02f40a8844b05160b14163860304aa092401c871f0d7204d423e40bd88820f7427181c5026a02f207fc0ff125619a443689dd13b60454534855481ff04140a88695064a18444508255140a071418e86b901fd04161438a9f154e029c2ec86b712de29e444d81090cd20124145843b058e09543a88611022a1e1c2aa40ff906209ea05ec6b9024502b6225828b0fbe0d1c1ee82c6814f01241458a9f154e226c554844b050e042405382e1026a15ec48c888904aa0b1c02683bd0881029e5538a9f1136077c0248aa9093e0a1c0848db902ee34c465e8cab02ea2a0c57c895f0efa0a2c2258d071d36285474580ab12b2151426884e71c1639244cb8c2507522b2456a8937014e077c24f8cbd02ea2a0c57c895f154e226c14381091b72139c4cb8c2507522b2449b81770efa341c74d828b089628544ac854509a2294c7058e4902ce30e405681df0a8a059c15e8aa711360a1c08489590516294c4be83f1025626e435b84a7123a0b1c43386d50cfa1a5c12a89eb0d62031c23e40ad815a02f404589a30b0210d40f982b1158600dc241825a817b30e42a2816706ba32f40ba8a8315f2257c6dc84e707522b2449b8ad512f6341c74d8e21066e1eac08b80910a8605140a8896903e60d1c56182c707ae096a053c0a708962564145897d046e0fc409586b7058a0b1c36a82490c061c7c01c81350d7209e2053c0ad1c420cdc3d5878302a2))) (q (ReplayFast.packedGroup 6 0xa4c25d8215062e1f0c07c8931102613e4088812714f229d409686c9034e06a43a685391296193c1ac4147802e003c00983e5028d060e2258db9134213441458aa1018a002c6798cab02ea05c4744816314fe34c40c18a211d35060e61c847512be060c3be8cab14fe002c61c83a71c9201546988cf310d632f408584e70ef205da0c1cd3119e632ac0ba817108ea257c49b886b021505de3208ac2818b2a9c0b1800b14fe3924698820719e6117c2348e9b12de0e9c303817708a210a41a887831872295c23a88e912be0ddc6838655112a16240c18e89030a19e4286810d02661c5415184b51b721344062418582c629fc3c18469142e2a7c0b38545057a2a820c1c12f07ca06820bbc16314fe05dc3c18167040e0d442e88013001e138c09b8aa108d22a7c4b78a17154e226c5268185154e29344b789b708d22a7c53c889b14ea060c3e1893107f6130c35d8a090e9e204c06583bf0552151c2f541858d3229d40c187c31262130c504874f10260aa44d4830283072a7c53c895903c60b1c4df818184aa1d420bbcb0502c610e20b5c2f904b5056e17080ac809b0a2c00b80130099055e1458236829f1fb410541478e9204820a1c44107920132085c09f197a139c16a405799e6388402b40fb89de08aa076c2070b46037e3fc889b12621e5a010c0211129016e28d805a81ab33cc552817114ae11d465e8aa11956139c3bc8256803b008c00e409980f6083c258819e812b2a9c004888f153a24d4011801d012a02641914045808a2a7204dc44b142a00243ec8294805b002454f895d0059008e0118a9d154200242c685bd05e62a7a042c009153a2a7c2d886bc8047008c5518a7e80e70b843c6404581220c7a011ca75004628fc51e8a2f008a01cc145809b01aa008c1458073008a28bc51e8a3f14ea026c32e8aa1153a002453586690eea021454f82f30b66255c2b180df00122a7c4ab8a9d0b660bcc55086690eea024415a814f02be1daa06fc5df01761d4c33a84210dde1f5c30b852f0a0d035606a83f5133902ee508800881372a84143800914d619a454e877508a212e415589db13ba149429585df08ee1cfc07680df04e2110c1a9408580460a2c1dd815302ca058c11a84cf0b890116011828b1552050c1dd844b02a603540b28045099e1712039c023147100b60048a9d012a166a011ca7f00122a7c0398957153a16cc698856f18722bcc452802d197a158c1ec810b093e3a6c042808f013619fc19e802315921194706895f18462a743828af30ade002450f858905b6341c33f8e49114e2a84655828703e6086425a8db904ee3a2c0c6872d0301021654e8009114e1a34225849f1d36002454e8a9f0b66255c2b188a700e60a2c5508cab0eea0a1c27382191b7215a419e8127010a3a2c0a38e0d14a6160c131830b05d2235c07d80ba828f308c54e8a9f0e0a30e469882f70ade2bcc452847b12be24dc2b8821d0b12392416d82771a0e07ca042c00914d606344b78a4f0109042e0048a9f00e62aa40c687370e621cb439a8a7914ea2a8455481811552293c4b78009153a2a7c2d989570ac60bcc535828b056a1e2c51885df089a28140ee851f0c4900b61698aa3044211a40af8009153a16cc1458aa9031a25bc52787370e621cd40168a7914ea27a408588cb073a2a8410486cd034a140c1da85f107560954299855a80e729fc5538aa301aa0b4c0398aa0828b38a41bf81048257002c5518a7e822f27f424a8758821b32f41ad40458306011411a410983a210ec14883fc820b12a419681d281a336e412040c595860152050c6930d1e1be2043c44708aa1102024caa71c1a13bc1b3400b94fe002a01fc69712020e5c0b38462804b18b40c8401b862209243bf400b804a2a7c5548a4f00162a8402480a100360e2c183806b013a1e0c0438217044a13dc12a8159007e081c1e98a3b154500fe5548a4f12de0e2c5508087097227744ed80a109ee0954223844f08a20a2c4ff82cf14f208c455a803f056e051c01c827f055502760b2816315d21c7a043caa912de0a2c21d843907fa29e401a8585007e0b0c159402580160f54024400b803601240058aa90896094c145838b00d6092c01288e0801725bc00d8cab1542012469881df153e30e40fc81051d3603140058087089602746dc8a79007d02766988049154232ac00d81df187207e40828e9b018a002c043845112de112c4f28a4f097227744ed81a51d1219a427b833f02ee32f40ba84e714ee2be44af8589153e0e9c683828709a2392449b816b04b62d6c53a8a791c1a2b0c2fa87a5117e0ca435b809d12b230944d68929075629a441a850e810f01ac54f896f05160e2c0438a79007e094c125802509c5021e035833f02ee077c65e817509ce29dc57c895f0b1230e454f896f074e19a45278d07050e0a2c268838b1c9236e40c4824d126e3a2412d816b15862d6c706823d0a8a256450a85d9028a1adc0f98c25132e160c471839305c220c40b381b908d90096026803512d61612005c1df15422a7c0c68719021a36e44b78a4f020a29ac04280c51d36012400d8cbd195605d42738a77074e19a4143828b1c9201ac0c48e8900161144214842f034a1e0c3178167004a25bc55088a113b6277408440258d2e049c2a1808706ea3094012400b818a006c1458a9f031a0124035896f149e) (q (ReplayFast.packedGroup 6 0x512010ca9f000603b450a84cf0042058c0b281510e3e2a8412c823907fa14f42a182450cf2059c3fa40219b9a03b450a808b153e023c4a48db90076002c6798c39154a05c452b84751a0e19541bb81e911762b8c4d085930e7a1a1465e80910c5e14ec0228e21100e3a6c10389591c9203d4550837301d21adc22d8d310f060d441848c2500420894059815300e2034434581d514ce3a2432084a3154e382c17d81930f5632ac0b487bd027903d60b387890f0503b601d804c81a717442e681fa809b29fc4354045900e011454f853b0fb2256450a870910aa217435b82e101722692022ca6b0fb2229c4b78a9f12b215143a988550bbe1adc513403b953e2a740048029100e25bc3ec80b514d6057c3e580f500522a743e5815f153e16cc4ac83bb08fe121c242804d01da023c001853b0c46088427583ad012e034c0f08aa1042205f402285c1007503d60e88a1710a2210c4eb80f7082e03d454f85b312b214ec27585910cee048a07ac5df130a0252076c15f153a00243e583bb009a2a9c2428a6b0fb2229c4b78a9f0b66285442889d70cf2177c0e589bd02ce0dac06981b502fa2992026c00914d61f64453896f153e2a742d98a7f126a0c2c53d8a7914ea08840fe8aa10422240c2bf804d03e103a650a8a9f0a8a1e243e9887c8053008c01440d394fe1bb2068cc39036d0316554844502c21ba205ec4a505c9027e456865a80ef05442a18aa080cb059c3c4828480c7008c55084e7195633cc1bb814080bf00742ef8aa10176207c37484fc80b7059c3ab828480a3285c21b404d900a285c41988cb1055011e0458094807320d4426884b08f202342724025899a0984028400f8ba2173427a40058016058c54f8005040e0094032835110d617443c181670cfa017c6798c39154a05c453683771a0e088c10e80630b1234c4724800f1c1a01ec2ca8e890072017c00583771a0e33cc02684b514fe34c443582030e2900e601c8aa1021a1c5402385911c420df419f89b30f7a084c235822b00ce0a2c02d4047953e04dc17080ad0516016a01cce9b074e002c0b18a9f12b23924012807b040e165474480390016058c54f807b040e1654744813705c2171c19f883f019e1ef41be859114fe1e0c0b3867c8073011c53f83510f0617440b3803880cb1a4455040639a6221ac139889480bf002c6798c39154a05c4536895f1a6229fa026c7590f0a12542c340479c420df419f89b303b100e650a8a9f0a8a25bc35a860f03e100165508163040e168c01c800502c62a7c4ac8a7f0ba21e0c4358167008e285c0e84047900a0a2c3004039801633cc0b18c39154a05c453683771a0e088c655809f0caa07a410e8a9f1c92003c7068207004a01ec2ca8e8907820f2c0238e9b0f760e9c01c8a7f0ba234c43c1886b112a059c08685890a8a078c50a871509be12d41af81171b7209da01cc2070b4500160b182070b460094031800b02c62a7c4ac820700f604b42088039009a29fc2e8878310d6059c11282170e52151416c85e5086e10e402f838501a601dc08d812501ea0012031c16313a6002c6798c39154a05c453683771a0e088c655809f0caa07a410e8a9f12b239240078e0d040e01ec09685951d1229fc2e88d310f0621ac44a8167197a04342c487290a8a078c27382d9122a1c54052838f057a218c39284b50cf21d6428684fb0bce30940bd84ef021e05e40f387ab1d361ef402d846b038607d2026c2070b45003e54f8a7f12de058c00580ed001e0a2c3d08db9134234c46798c39154a05c4536895f0efa2a844ac8e49149a081c012807b025a0ddc68385951d12168c53c8a7513d21e0c2e88cbd14ae059c026854509ce19540f18555112a24dc02d8e9b136e252c50a835d0d5e07c44318c2504b601c40bb405b88be2882007c5d9026e1adc4b7800b02c62a844ac8a4d004a01ec1038595001e004c53c8a7513d21e0c0b3854503c6016c74d87ed104226dc074897713f223d202dc163001603b46dc8dcd1a620ddc6798d071872081c4f48a570caa2254345878302ce19f40f18545009a29d453c85a312de2a940b88a6d12be22ec4d0877d15422564724802500f604b42ca8e8900c6058c00580ed1b723734698837719e6341c61c8a570caa2254345896f154a05c4536895f117626843be889b1c92009403d82070b2a3a240078013026e1fb44108133021a1c5402d80bd0b22274c17087a50f2d018e4bb8a1506ba07c40b5402592de0092026ca9f14f229d43c18041150900960b1800b14fe3924553889b009a2a7c0768db900c6112c7448cf318722a940b88d3108ea109c4af83a7154211442228207026e293443780c500ca3a6c2ec86b712b22084099886d13ba276c4d589af09c2290c1e68a7914ea048c3c18025019a13ca062ccab19e627a408540659b9a22ec553868b06de015453587d90261018e0b18a7f0f06059c0268a9f154204dc03186dd06c62014056406394fe34c40058cf302c62a9c61c8aa502e21e0c0268a9f01da081c2d185d1141e11d44af842702ce2a847248017001e004c09b8e9b00ca201417088e11d12341c1bb8655112a018c0684065953e04dc43580ac80c7164433e404d818a01344b7800b02c629fc3c18167154e060c10383510ba22a7c00b80130eba051c44d8a4d09860fec22888530266068c0cd806300ca) (ReplayFast.packedGroup 6 0xaf433c89070155028650b81d0800f29fc0f680a30ff604dc54f828b016602c41fe85d1154e226c5508167167a1a4c539815706da054c4e98aa914f229340038aa7153e256451980a4800f028409181330d421ee428687510cf2276c4ee82bd0a721b8407280e7126609bc3168006814b2a7c5548a4d14f2226c0b380a511a9028e550828b016602c41fe81ed0ba20c44051815312422a9c55480010cae2a7c0b382550ea225645538a9f14f2226c05240a3816602c41fe81ed0146285c0e840a3814617445508167153e047c553844b08a21b840f140a594ea28fc2ee8976814702cc05883fd03da0e8203bc4f50f06058c201405b8a72016c3f385390122023c4ab80970b2206bc0b380a30442059c51c8a7914ea14e44ab820700ee17440f680b30162193c4d683fd004a02dc1d082511542293432b87b908961d3a03bc0770b45028e54e85b30831016e02d8a9d0c46227a02dca7f040e255c02d80b100de13d40b382d103d618d406c405b92ae293402d85d10b9a16cc5518a9d040e07fc27a8037013e059c29c81511542000438980a3015207ac05287b10d6e285c077899f0a01016e53f89570b422a8405c8aa312ae19340b38aa10fce009453c8a750006022c057805b0f060ebc05981630e3e097418a83fd04b20c443f4894b0d06060205cc08d153902be4ab864d02ce06d204fcaa3040e03f2044c5c7153d01fe10383e907d6092448f812080e33a245548e9b02e5019e1be824e80bb139c5504057954e29343fb405182a21a441a8404d954e223c5508015153a011c49a8a4d12de1fdc34b804d064e0ef4225849f02a2110450a8161109214ac09c81f0809b2a8454e8aa7111e29343fb804712de29ac49a8015009a014454e805700ba16cc54f405d953a2a843b98aa7008e25bc4478a4d0fee29d453c804d0d2e24d4000887700ba15e455080b5024619dc54a405d953a2a9c1f387a701ba0eac05c814880af2a84553804714d625bc54e888f149a1fdc49a80150dc2177c132845102c219d40a1834c80a31c2c37085df04ca11440b0867502860d32026c00102a2195c06281e5153d012e385821102fe07f2022c1cb0d0100ee00a87fa806f17442e68350801f034c007816f0d6d00c6145803107fa12da012c025100604a4041806d01022a7c022854512b200ec0058021099a013409d8c39154a33cc0b8857114ae11d4683865506ee07a42158cbd078e3734724873d00961e1c3c480f50f2234c40b181510e3e22545508cab021a23ec12c855708de0c44130898f09ce1c545538e0b1b72275461284990f5a19cc4a180670186226c2468e8903ae15844948a750f561ef44958ab70ebe00dc3fe84dd020a3abc25f816905fa0672025c73d100604a42668a9f0a8a0f1c4ac83e309da014412c8b0302c62a840848693009501460438aa10ee21a4c3e386b9142e014450d89ff115e0c84188826111f612643ee8aa7083a226c53f892900e202bc0f680f6806f0cd42648056804b00841e387930076011454f802101aa2a842a283c7154e00940b1882101ea07440998a17057a00dc40280ac806f1b744b789b110d90096553803b008a2a7c01080d5009a0a7439e8aa10a8a2564266813b078e0964043807f0b8224d406b816502a21c7c000831104c2048c24c87ad00ba059c0128097062a02242118255006e046c06d84f1013e290407580e8804b2a7c0b384cd078e0c4413080870e7a081c383802501da000c08d811909d61174066899f130101761888a9f099a15144ac83e309da025c2c880c702ba09ac04485d5082a017448487c90d2e03da06bc3c7010e1cf42668a9f0a8a081c4ac80f5086e0144276845d057a025c33c81b103820474076840301ae048203fc04d01aa0a7454f895904b21514010803b125229fc17080ff154e2a7c01080d5009a0a7451f8a4d12b224a4170807f14722a8426683c702ca1c7c18882610f5a0384074867c81ff03d43fd80e109d903de231819681af00d406b40ed899a0f1c18882610fba0ebc0c3871c81c3031c506808881ab2a844bc8137153e256401d8021099a01341e380d500ca02cc20188fb06222a9c3d6889b04b2098407081670d1e118c51f834881c30c5407480eb01c610542e740d58cbe01143478979026e2a7c2a2895900760084266804d02760f1c1f181cf01da073c27683e30cbe1a3c4bc8137099a0f1c0b2871f11f60c4455384990f5a1f7444d8a4d04b21274130808701aa2a9c54f8623126a179c2f085e505da038206ac0d508c607b40f7807081db03b41e382590dba274c028844b10da1fbc05280fe81db1e4c55340e98a8a2564266813b02ce2a9c52684cd0112108c12a80030bbe1d3a06ac2bd0dd62074068c7ef0d2d01c610384f5040a08943b1811d0e45013601d8045153e151410385d10b9a172c2e3835100ca2a8438f80010d52048a022c7cb004300ec0268021100e00ec54f804501ea2a8450a8a9f0a8a25bc4ac835d06e61adc05683e3100a177c09387cf1086054c4308a29020e1d3a022c03b001633cc61c8aa502e2295c23a8a15153e151465e8021008a38844b783a71d3615c4724816302ca05445508cab01aa08e41fe847909ce1de42158d0715a6136c1bb8a67128a0e7c2638aa71c163a2420e83a5136e26cc572866f01d21eac3de8d310b4a0b8c38a84dd00ce)))) (q (q (ReplayFast.packedGroup 6 0x1f6454e895d14f6006c01c81950ce2177c2dd80cd0a7e1a9a027c01d00060ce4551804b02be28540148aa102a21f9c54e808b108a14f4385816701e227dc2da8a9f12ba188c00d8039134a1662025ca9d1542012c2958091011e00740018339153e14ec311804f0b6a126c41e8536809f012c54f853b003a000c19c87e71542254c048808f1546224c54e8755110e1aa4014845b011a20d4432404b92a6015c131801d0006224c3f38a6b0fb223ac066804b153a16cc54f404b809e2a8400e80030fce0ce4535896f0fb22a7405a85d9126a29d453c81230cbe03c402580f302ce1c6c50e8a9e809707f4108804b10da18744ec4057803a29ac4b787d913c219d450a89d8809f2a744028720809b16942098006809715fc00e403b85fa0672009c0130075001e00380030955011e4f3804a808b02b454f403f801601fa018c077154500ae05d801c804b002c2ca4021801601d200dc081010611242a0806d0cae00e43b740179956042a003c00703a5002e0058022801b008c679856f02e1001e1a28003800629fc5514003953e0034001801d12de002453588a7153a29fc00380250516005c001800912ae2a742d98a7f000e158c00e8025013a0c1c006896f14d61f6405e8a1512ca0bfc35780bb0d96012a00bcaa7008e015c026871f02a6005c0628aa0802f00244ab8a9d0b66007405d804502ce07f41fb8aa0800f001c01584cf001a000c00e896f0012255c5358a9d0b66158c00b896f0cea06aa00bc0bb0436059c4e781aa800f0034001801d12de002453588a7153a2a8400384c501260c4c55380570a12153449a88dd00fa1d4c4f0855a800f000c53f866100520a2c006801d12de00244ab8a6b114e2a742d9801715421984014800912ae2a742d9801d07a21c7c2b182cb105a086c05d85df0cea10844e8805f0da6001a00bc98500ae01344ff871f02c220b4022400791ce13b2001c00307a20f4c201803114fe027a001c003000e29fc10380030c1a00541888011128a2aa40128017130a019453c8351154205442a180a904a21512003c03114fe027a001c98514fe00fc2678aa71136006c05880b30ba2081c0068311051e09144a282ef155200844b78a7f02b221ac5508255000e26dc3a78a790f06276c4ee8151010e000c2a18095075e0abc0278422812b000c2a183af0f0e068c1378534810f27744ed89e114f200840ac8255154e226c09380e7126624ac08a8a690aa900fe103886b015500c60588340803704ac011400d878e1e4c553800d14fe2a8a006c3c70036201401887f90ca62a840148207007e285c22e8a9f0a8a133404a80a50cf213341e380870ca600a400680290e7a1f7c341805b02ca08d405181b4801b2aa4012800d016223ec051828508c6292a052c2bd02ce1e24032807701620c440128a92812b004c09f80251551016e1c3840c807f00c41e3801b100a194c014843706421a7c0b28aa9004a005405b40319542029404a8009040e2a2422f801b100a0f1c54f8a8d148e0c8453c803102ce1e240328077007e02c450a80b9072d00c654f89590036201422f83c7148e0294544805b00620664526889b0a861b84057854481731bcc05440af8cf6246c1f140a5803620141e38652812b0f1c0188a4d08be006c402889b15120294045809511e62a3419080b702b2095420a80e701c6246c05c40a5814a02ba05cca9f12ae101a05bc73313fd02be02d83c70062066400d87cb05c21a3c426880305c2212c2e186770cbe034437340a5826a2a2402d83c700620664526845f0036201454683210ad6095451c8155014a006c4028a8d08be0c8409a856b04aa0f1c02d80310332293407c874f024e02bc48d89331256244c54f89a50b2218c43268791064902be02d81350036201422f8321151a15ac12a8031149a1d3c32e82a505422a2444d829706ca228c03e80c911b223b406d8a7514f20c9454f8637134902ae0038076814b15d4509405b894209d4189831107d900c600d8aa9100a128422f8a8d0642223200dca9f014a0f1c26580ab0d062aa401880af014a00c403280ab1512081c22f828b1542014402d854314f2168c5468321016e005400d80a9134e26c41cb40b7951e1c7a057c02500de1532018c959078e132c0558683155228e417780a51136174405980b112522a840128933125629e422f828b00620c84523894f04aa1d3c2a28325134e1a52055ca89014a081c18883130e3e29fc2d180770f96001a052ca9d0616002202dc15f044d00fe22f828b078e19141458aa11362006c4e489cb138619e454f8675099a02ac5548751014a1f043dc889b12ae00fc1318a3f00b500fe475858f0b22195c01f40a58012081c03b8007014a027a055c45f05161a7a00dc311003606043bf40a9954e226c1e1856b15520954526875113ba177c52d80e6814b001c03780a509021532052c007014a0c4c2a781ad09250296037800b090e11fc2a781a70f5d028e1038a7f000e0d440b280a501460ff2052c207000e29fc1a8816302ca028c0128aa909422662051ca7f000e081c1a8816302ca005403788ee81432a7c486815a800f2a7c550816703da02cc05883fd01420a2c05980b107fa07b411b800714fe028c3fd85d11542002c05284a1025e0682052caa702ce2a7c2a18aa9149a274c17881e2814300942a28aa90142) (q (ReplayFast.packedGroup 6 0x12d4474858915423a2454f854512b200ec004803314fe2a8c5548207000e13d40b38aa100262a7c37687bf008202240f183c480832aa435d85c30fa900ee6dc872715863a6c007835d069e00ea01bc96f0e9d00ce0048a7f1546081c5548005000e168c0b2801900d6048400084f51542059c00fc00914fe2a8c1038a9f0a8a256453a8a79001e26b200cc00914fe2a8c103800709ea059c3768aa100262aa454f854512b22d6c5538a4d123a2aa45268a1512de08a2003c00914fe34c4551800b19e6081c3768cbd0c0e30e423a895f002e32ac3bc805d0c8212d455480051a0e23a42c48e89153e15144ac8b5b06ee17440588797080639242e08019154e382c12c80df132e045c6dc8c2500ca2b0c28287ab001a1ef402680070dfa135c0e3813b18a2313c3d180c3017e046c2cf8dcc803300245ad8a7f15461e5c2e08e491552001420180b31a62002c67982070dda32f43038c3908ea257c00b8cab0ef2017432084b51a0e23a42c48aa100262a7c25e80190f0e25bc0198727048e06ac302859d003e01346dc837d158601d2019c00914fe2a8c5548013154200640b386790bb606fc0de86d7153e03d43c380b3000a12f42018959110a2d6c3cb85c10162096412385d30c0a10bc00f82b9085a08cc3ce401f955225bc53c8a09104a17bc27c4019801229fc55180b3000a12f42018b5b0f2e174410386ed153e15144ac8a750e52078c0898a1512de1824480860104d22592009c00914fe2a8c103815106a2006406f8db90dda002c0fe8d3119e632f43038c3908ea257c02e8cab002e0ea449b8013022e382c0178ad70c822b0a009c00914fe2a8c103815106a2006406f8db91a62002c67986ed197a181c61c847512be005c49b8b5b0f2e2a7c07a8959006e32ac1d48aa10d1e23a43be80331c42078c0598e4900262aa42a28a7514f201744df835d0ea2011400286410e4a23140a78ac30946382c006804c8033002453f8aa3040e00cc71086ed001639246988cf3197a181c23a895f11d201745538e0d067e006453f8aa3001630e45078cf31a62015a00cc589136632ac00c80091d12054453f8aa3040e1bb40058a9f01ea256401b872916b60d443cb85e914ea29e45548041006607f4553802f00f630940598e49002615146988cf3197a181c61c847512be23a41bb805d154232ac00b86a914120d741d485891a0e0014022818f0c82053c31784b51d3605ec00f4019875236e43208ac315aa0062019c00914fe2a8c1038a9f02a203d401b8aa906a2151431c80050806000432b8aa0803300241be87bd045e081c005862715523a24019800700d212c4115801909dd011e16383948077392400f4039889622c2019c0091d121eac103800b0c4e0df43de804d000e00ec07d402f8012081c0058627044a085c00c84b10065006e0048391003500b6004820702c60d42015c067011e01b200ec7390011006e257814c801b146425a811700ed002654f800914fe2a8a004c009153a0cba004c02f003a002454e800d02be088414d895d0a8a006c01586530802025c168802d0db201fa015c00914d6007450a80390fb225bc54e802b139a1b6430f4003800608b2002c003000900f600180a68053000c02a40278006033a011c0030079007e001825a803700740048a9d04361b44023400d803a00344f0867500f900365508a9d001a059c00d8009153a16cc10d401b803a25bc004895d0a8a2434168858f0b22049c05a8072801b000c00d802319e600342dc8a6d01020ddc0f4821d1b721df470680271d12308c0258ad500be00a42688cbd00c601dc1098cab1a0e2a74382805d1872297c561801f010a34c41f9804908d639241bc401f8006006c0118cf3001a16e4536808106ee07a410e8db90efa38340138e8900962b5402f8cbd00e2018c03b8213187232ac02e8d07003a002454e84d70b66007c72485df0f7a01f423589cf06f22944698839880e336e40118cf30096341c0818071003638340068a6d01020ddc0f48ad500ee141438a8a7f1a6101c6001801b004633cc00685b914da02041bb81e9043a1df470680271d12012c56a805f042601c472487bc804f2a84013802f00120d8403c8a9d0eda205424f844b010600744b78009153a199437784210c2e05b2041c02700120d8403c8a9d0eda202c04685b3003a29ac4b7849f0056007a03cc9570011009e03c849f0006020c03c84b304a600744b7800914d61f6450a809b016a275c42189891316261c4c6827b053e009c06585c10ab62a8203cc02f003a25bc0048a6b153a00a43ec8a1500f206ac4eb86cf0d86261c4c6816c80f300a40af8461053100be03c8008804f0a2c01184b304a6112c01381c5049a00bc155401b8012006a041c009154e006a040c02319e632ac2448d070ca901fe2ef807d803a25bc0048a6b06ad01e6402828b1329013e246805e803f2a7c4ab8562803301ec17e8301003e006402740078ffa1d8418d800680ef075c0f38aa680eb33cc56b807908ad005e00b8aa080db38841be82de80cb0cdc439883e809b3a243de82131d362aa474483a70099017e7068aa7067e20fa02bcd070f31013e1d780990419012e5508cab02ea2a0c2738cbd07522b4c08040398cea27844b786a680372a7c027801d00060ce4551804b02be28540148aa102a2224c3f38a6b12de) (ReplayFast.packedGroup 5 0x81c376800b1a6233cc65e8607187211d44af88e900ba00540088cab002e1de42c4800101be39246dc844b049200e400d8ad507020304163806500c2134c6e681bd00b61a2c44b845d09de3a6c1dc803c8003002453f8aa3000e000c55083bd0002081c3768a9f0a8a256427a805102ce28541ae800f03c6112c48084410f9e003454f85450ff206ea006c249008d001e004880514fe2a8c10386ed15420a3c145803102ce001c20181370089001e0048a7f1546081c147803102ce0a2c55086ed013e04d40504005801200140018a7f1546081c03d8025001229fc551806b04b100160048a7f1546081c00580030746008454f854512b2094c225838b142a0014004838b0006112c1298a7f1546081c005807b0746009401087f9003a29c415c812500b212f41984005800a001c438823310bd001e15d8035000e01ac52a4007801229fc551820715421bb454f854512b22d6c408879709ea01440b38a1d00890016004838b0896094c53f8aa3040e002c03d84d30746008454f80530f3e0ae2001c00914fe34c4551800b19e6081c3768cbd0c0e30e423a895f11d2017400387f91c9236e43be800d0006001465580170ef224dc68386410b3a2b0c0268075005500165548003074e3a6c0094003801200347108a7f1a622a8c0058cf3040e1bb465e8607187211d44af88e9000e1fe46dc877d1c92249c7448a9f0a8a256402e84d7154232ac00b8779126e00145538e0b022e285409d86410a0a000c3a5835d032a054407a400580122aa453f8aa300d61c9c04f80050805004e0048a7f1546002c61c82070dda32f4655877919e634c400b800d1c42181c23a895f11d2001c3fc8db90efa39247448e0b1a0e008a006c02f154200240068009000e249c5548a7f1546081c54f854512b22d6c74d84d7142a25bc53587d9144e004c004800710022aa453f8aa3153e081c376801f1362177c07a81511529004e353867705c218e40b38031139e1c9c1e4826b06962a9c12182550ea1003600387f91b7229fc6988aa3001633cc10386ed197a181c61c8a0f08ea257c02b89371552001468388e90efa39247448377002632ac08687790e2a2b0c03a804f004e1ef40068e0b00d61c9c00c402f800e249c5548a9f0a8a256453a8a7916b6215450a896f14d61f6417081f1144e0ab200cc71f0ff5004e75589e31d59001e0048a7f1546081c00385a302ca2aa4002801900f601ac25e81210026107452685aa802700cc5548aa1006e00240198ead14fe2a8c5548005040e001c2d18165003201ac090800109ea00bc0b38d31001633cc3768cbd0c0e30e423a895f002e32ac3bc805d0c82))) (q (ReplayFast.packedGroup 2 0xc04f806f09a61904225801b044a0bd453a821714f22a7c2a28007142a2a8402886950296129c37b80170b46059401680050c0e11d44af88e91b721df449b805b083e0b741c08ac31d3600fc7248e8b005100360048001000e000c53f8aa3016602c450040018012001c0028e0b154e29fc55180030042) (q (ReplayFast.packedGroup 1 0xc40b38005154e1bb454f854515420034028809f026a000c35d80428007002453f8aa3001633cc6988c39040e1bb465e800d19561de402e80010062) (ReplayFast.packedGroup 0 0x1229fc55182070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080480080080000040800000000000040008000480200000a4100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080480080080000040800000000000040008000480200000a4100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080480080080000040800000000000040008000480200000a4100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 50, 53, 55, 77, 87, 90, 107, 122, 175, 182, 207, 219, 231, 234, 243, 251] 0x8080480080080000040800000000000040008000480200000a4100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

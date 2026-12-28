import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1568fc)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2d857) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc2a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101b1) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b3)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10615d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x85)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104151) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc52835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a31461845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e6394718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x188f0a2ac)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11719b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1151d9)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc49833) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ae31c2b847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10d197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18c7112ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea35462855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c48821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba35469855)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1887092ac)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x73066)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b5)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c63857)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e634c49853)) (.fork (leaf 0x106a0b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2944a835) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18bf102ae)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469853)) (.fork (leaf 0xee19c2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d1a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc51833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1161f7)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10e195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15787e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd618c2582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1181d9)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d459835) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1f5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4c821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18ff1862e)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x102181) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x101163) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69857)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdce2d28a6d0e850db60ef8323115e247a041cb4108fe121c04184a303b90dae59d813909d6062a1b3cb3d15e61fa21b2c1e90f5e1b1c35f4345827212421a1cb3704b201d4066434184b206cc126433f83d21b1c38986be8677069c1284339878e0f0c0ee418f831e2cea198cad514ea2c82197c81106450cae422884b16a10c9e59b808104b20332191c9291246077a190c5a3125223c218fc43b0a290c763338b36862f267c4d181de862719ac59b431197261f52185c5430a150c0e1ab8353039d0be603b80c885ef0bf414342f386720cec0ee42efa01e407a13ac2751c750bb613a8e3885d709d471b42e984ea38d2173c2751c65081e1038d4a85cb081c6a442e3840e351a170c2071a890b3e1038d42827b04f469e42cd827a34ea165c13d1a710b2609e8d36858704f469a423f847e3472160c23f1a350afe11f8d18857b08fc68b42b1847e3452154c00b1a1909b61368cba854b09b465c42a384da32da150c26d19690a7e1358cac847b08f464b429d847a3252121c24319090a6e1218c8284bb097463b421584ba31d2107cc67041e085462c4299841e315214acb350dd10a4e59a861285232cc42fc428f965e0afa050cb33014100fe597803e85132b742f987d4850f0fdc1f2428396761de45e9877685030d7c0e7427f8efa1b343a442798d321a6c5a8406780ce073a13ace2f000238c2139c93912762d420c5c18b167509be4fd89fd03a1099e3a48bc90e8d09066468c8f010d027e308809f167908fe68881e91a2504f66988d33027704ec3738b3d027a2d0a09dcb3b02762d0a117cd4d1a9e08460b0870f1675081e69f81ed1a81081667e8cfb19a22dec669400b801633dc673400b84de09cc1368cbd04d632bc1338c9b0486322c1208207042208bc11f82050016407480d8c1a8017002c6144205840a30da11fc23f188108be1178c4e8423084462f4207840e31ba120c24118f909ce65f8cce84df09b4135823d19c633946688cd3197e332c65d8cad192a32345b78c8e841f083c62181e11889083e1078c4684db32c40f58cb284d708f41338c98847b09ac136823d042a083c6348c6b18c6315c62c8c53188e0364622426d84ba31e2135c243190d099e133825d048231ea133c24319110976638800318e5090e63f81e319010906103823d18d9081e108820718b908461178211189908be11f822f187d08fe11f82412036406460c42418016309a11fc205186908f6103821518b5081e1088207189508461178211187908be117823d2032405c60b423d80163092117c20518650856103820f1891081e1088207187508461088215202e405460a42158016308a108c2051861083e1038c39041e08448099011182108460058c1e841f08146164207840e083c80a90131825083e0058c20840f30bc102cb331855002e5978c1c801300245e3800a83ef00245e2800a83eb00245e1800a83e700245e0800a83df00245db800a800f00245cc800a800b00145b0800683db00145af800683d700145ae8006800700145ad8006800300045ac800283d300045ab800283c700045aa800283c300045a9800283bf2cd45988b4c83bb2ccc5978b4a83a32cc459a8b48839f2cbc5998b46838b002c5968008830f002c595800883072c9c0054181964a002a0bfcb23001505f658f800a82f72c240054177960e002a0b8cb05001505be581800a82d72bfc005416995fa002a0abca8d00150556545800a82a727ac00541519182001a0a7c8bd000d053645c8006829722d400341499166001a0a3c8870005051644280028287220c00141419102000a09fc87b001504ce43c800a825b1c0c003412b8e02001a094c6ff000d049e37e8006824b1bec003411d8df2001a08cc6f7000d045e37a8006822b1bcc00341138de2001a088c6bd0005043e35d8002821b1adc00141098d6a000a081c62b000d0406313800681ff188c00340fd8c42001a07dc61b000d03e630c800681ef177400140f58bb6000a079c5d9000503c62ea800281df174c00140ed8b9e001a075c5cb000d03a62e4800681cf171c00340e58b8a001a071c5c1000d03862df800681bf16f400340dd8b26000a06dc58d000503662c5800281af001c2c4800481ab001c2c38004819f001c2c280048197001c2c08004818f001c2bf8004818b000c2bd80008187000c2bc80008183000c2bb8000817f000c2ba8000817b000c2b980008177000c2b88000816f15b400440b58ad20022059c501001102c61778004815f0bac00240ad85d20012055c2e5000902a61718004814f0b8400240a5854a000204ec2a30001026e1508000812f0a6c0004095852a0022048c29300110236147800881170554002408982a60012041c151000901b60a7800480d7052c002406982320002033c1170001019605b800480c702d400240618166001202fc0b100090176057800480b702b400240598156001202ac0a90009014e053800480a30294002404d80d20012025c0670009011603280048063018c002402f80c20012016c031000100ae0178000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a02148cfc703e63f22104c027006a2cdc2aa8535003200dc01c802903c20f8459b80031672082459b8a6d13ce16dc43186330aa21c2408e8bb309621362104ca6d13ce021c1ef8bb30962147c22d8397019e1b3c36686d1079e2d0407782bb0752069c297829106fa07f42fd8391041215f430a8292872f2ecc258839709b10f8601a8b37004e14f42ab88510a8e0f822abcb39006a2cdc01c802908022ecc2584555908221442a383e0872f279c07c83968aa303e407e86868a8f2e44124453d806a00e40148b391766123a29ac045004e009429a8b42884709c4211453b9dfa0f2477f453787f20f9229acb3b027209c40ca441190821042292caeb15e2103a28fc45b0bde17a41bb889d0a3e077c0e8877d0e0e1d1a28fc45b0bde17a41bb889d03a21b040ef451987ce2ebc1f1409f813e2ce228bcecf1dc914263868a83119211c2282cf4503de3d1a280ca8314bd134e7f484d289ff0d741f144fb8fe62cf200cc02900320f8c1a544ef908218cc58b8717039a20da26fc95107c502d63248657016a137a222c4451fe5134e2228ff08033006459c802709a6218c43a83a889a7006401a8b371672027c21844218a36144a20bc513171e142a1e7c417086221d41d4c24b171a091a1cbc417086221a443a8b3d034e091a05acbcf0d05006621081e1000600940138039008a00dc01a8b3700322ce405a8029072e12c426983a9072e0e3c5368b3b013e2324477892309da077c277827104fa137c08983ce87532d141d481b30a1e1482263c841098d13d62f7852106fa130615d84c0879f105409283ce89df2cec0ca818f17062d0a276ca6d119223bc59d85e104de12e40e8871314b22a14481818f04fa10d2269c3970752134c5a28b430896142c5c7851289c7242448188ee89a729b4269802500522cec01a8b37006e0e5c25880b51672027c0228039004e09c413e8b4309d6064409d841501fe136409281290e82137e32486570d01136619188c911dd134e0128b3b008a009c0c784eb1685131e38b811c8983229c5a0411d8e8a04743a1448d9fba14d47ef44518e261b043a14437825204943a040b5816a2ce404f8035166e00e40138029072e123c258840110a2092c43a843193ce16dc21a420d891a2cda0b7c62f0bbd02d61cb816f1672027c01b8035166e011401c802700520094001848f096210044288249049608342478b3b166e12c42008851049609a413e80b5049206d42088b45109e211c53689e7119210d422888ef124a248c4818431086e2d0c09d8a5d03222c4c27283e516a2104c0fa8b4f07f112ee09581270e8105be01483971672027c01a8b370072009c24784b1080221442088249049608345a28a6d005200d401c8037091e2cec0138b3709621004428824b04fa2cf412481b5109e211c0228025168613ac0c8813b082a1fa40b78af1081e232447744b988b60ddc44b8899168214bc1be44b193b20f92247cb37085227641f2448d87aa10a4208840089171484287448986fe2e741c043a1888a37fc6fd8e111c1e387c70e8e2d1c5609d41768e4f1c96397c72e8e6f1cda39f46fb8e7b1d1e38347458df31d46386c74f8e091d7238a475a8e1905d63b447138e471dca0ba472d8ef91c8639ac7878e591cf23c8c7348e871e6a39dc74d8f431d063ac47a88e971d9a3d847568ee11eee3b2477a8f8d1dba3c2c7d08ef11e3e3ebc7838f331f763c6c7a08fc51e623d3c7e78f3f1ebe3d347b98f5d1f123dbc7ce8f851f563e647dc8fa71f863edc7e68fc11fb63f2c7f18fd7074111ce0ef8323118e223c478447194b2303c52b44698efe1e0c5a844679f22129c7c9445f9fba14c47ef445d835a145222dc8ed17fe23aa22cc9af16a111167f681f51fdd10de59e8b3703c200344fd826f085618bc21886690bbe1a245548444886b10dc59c4113822604543a0443396721d6c3ab8436885b29b4464871714ad105e59c85b7086507363e187c103a102de4a7841681472ce432886590d0102865898b2880332ce44f3809f006a2cdc01c8027005200642db8433086a21d421b40199672279c04f8035166e021c01b80450072005c0138029004a003459d81cd016a29b4464842d08521004477884710a2213c2088925124e09a4138827d04922d1459e80a1036a028c00c856f08262ecc1f283f9168610c409d8191150a139405b81f516a22c4c5788b2888a3249c53888ee888b1fbc08b81de886f19ec5ee867c886b2ce459b80870496214420089d9072e0f92219cb3910c618cc33d4431967a10543f4816f085f2bc45a8442d806a2cdc01489d9072e0f92215c7bd0f7207421d0cfeb1fc20e82213cfb314ee3ed2200c401166d073659c8b37010e07342138429966e21043198662884f2764212cbb307c9108e0df8246883f1c3452f441982121d0a20bc94d03a106560ca8b3a882b2cf43f98bf30fd5104642881b30491103e492892716a110063318bdd0cc1073612381cd04950f86428833a87bf1d0c5f3874087bb2ba45778b5087ab27641aa83e487a324645ff8916879f1d04477812906450f2e1a583ea8747228c56b8a0c87433fcc7f48ffb1fe240147fc900d2006402c177439f892e2e8c24c439d94da1c34541839b9192295a1ccc7b716890e260fa855a8247048c36b8b40870f210438b837286ef231c1bac89511d9) (ReplayFast.packedGroup 6 0x33d40058d0e8b7708bc6ac45ab9ab635aa160c22f1aad090e16085ab054633d4121826b19c116ae68582a319e2339a151c24319ba32fc12ec20f1985090e107829d1991083e15185ab0b76090c12e85a9041d16ee1208c928b57161c65145a9967231842dc8c628b2f38840038e228b27398c0028e648b2339c44668e728b1f2ce479b89e71e7116367d98a6f1f69117e22f8fdf091e3f7222fcb4108bd0a967ff81f7200109b68038009201109ae14e8ccd04da161c1358caa853b0a942c68241053916362c38ca68b1739545a182df1ca5084e1098b3c8b13376411d8dda8b0f327404f8c9e8b0b33ec67e86ab0d4e077a2c1c07900dd16061a682ab070515fe2cf874a8afb227447a457b939e27245a845798ff61fe419142ad80020bec1564577961a29ac52a457594f2298c52c42ad855a0a9a2b9ca5b180629522b8c5ed0fa915be4f8856d94ce29622b4c6310b3216522b3c9490bd2177a2b1cb39091a1586317863103a115764648a6514b1156e59e8b390c0619f408087ee8ab33e442568f928aaf2cec3b9853d01da077a2a8c5371026103a29ecb3b06de04543b94537902a20641914535967621a4372836e84332cec59c886906de10d4371860303bd04c659e854b026201ae59e806b01260772098cb3d02620862291cb45157a301c562428186b60a0210ec21d1679147e52a8beb14b9143e2478b4089eb143c5a244ef90c619ea26cc2dd092112e64f989f503a1123e56d85231689123659c867f01f6117634581de88a319a459b4437826e084a217c65f04ca0332213c1ab00dd108646988d503a1106625184a503b910464f38b3881f72ce433f80fb0cf50f565068b408433088c10d406b8426086403583a1844a0772100c1fd16d608021b7c76f16750cc65a182d309460aee24d8b8309290a7e2a1845c852717a4331427d8f321e545a8423d8f2e1e745a8420d9fca15347f34209936626b40ef418f90c613ba0a2c8cf13f6295207fc89711322d0407cc52f06f503c63678a16808b202c5a84039919e23b201bcd891b3d00d66ec82291bb5006601480190a31009e30187ee804b2f443424019806e00d459b8039004e00a400c8b4514da104401280450e1a0472022cb4514da2ce407c820c804b009c01a8019005200dc0228039004a078429a80ff166e2d145368411086e044c59e83d5167208345a1818f10e211440a281d10c1203c43f94145968a14fc22d889716820d3c21d842081ff2d145368b39041a03e659b8087168a0f5422d8bb307ca03fc27a838d06de03e207fc323119223ba07cc1b30a1d006601b8035166e00e401481e104122cf400c80f9167229b407f8a6d10d2279c2db841b176610c4258860908b607440a08a8307a103fe3be87070d821d1a07cc019041200dc01a8b37007200a459c8b3d10d22ecc21884b10c0629b426c40ef95d610ba025cb37020203fc330401994da08246e180451b06356c0138d4d006233ec154823f197e0094630820f04ba090c11e829f04da332c01a8cd119be09046498ca9054a331c66d8cf51a120b04697813d040e35646b5803918a60a6463282150536324465282a31986335c6798d05057e34b416682e51aae359c6c08d950032327465082a1198233546778d01057a34ac16582e31aaa358c6be8d911b5a35bc6bb8d8d1b5237046ea8b3b006e012c753801d1cc600a40f082931672106c6738ceb19fe0ac469382c905c2354c6af8d731b1236946de8dd11bda03e4077827d075103be59b89e7176612c4209841d16762cf4077884710a2213c124824b036a09a45a1814509622bac578840f119223ba0a2c5570276045c0c887ef09ca18242a881f50a6e2d3a077c2910a0a385459b89e7176612c422d8f29083a401c7498f391bde2cec6e18b3d1fea109c73f8e711c0a100408e84bb022610dc0438f931bb610546f380ef0c1e3ba45a1818f04d238840ca82bb028a0a4428284bb16863ba421b8ddb1f260474702845b1e52279c20e900717663a4c79c8b3b1fea109c73f8e7115d62fcc5788af51efa366c7f28d9f1b7237346f1853d1f7a2324228826f11de07447aa840f06ee050444b889903ee2c345908ed51caa2d047b38e3d1ffe0cc4298845f1b5e0df46d983c907a237247898eff148a377c7d283a0828b3f9c3f887a90f7e10ac6d78d9904920ddc0a088971132051425c8db71b3e096c76a8e5507a23d9c71e8f55079237346d98fff091a13f477f8de31b923ef45228ddf1efa3e9478983a081f3009c1498b3b01f209f41d440f9841201140138025006a2cdc01c81e1006e0a4c59c89e7005210745d984b1167a03e44238851109e09240da848f08321a24301867d0fde138c405851e81f32d0c4f38b3b166e2ecc20e84130962100420c83a907ca09a41fc80f88aaf2cf43f888070a3e232453f84ec8aa313f4050853c85770aec59b453d89d613f4464826f11de2974586840e832b1a343c7887e831f2cec0ca8b83031d147e46480a109db103c477448f967a2bac578840f119223ba07cc0f901fe021c59d84150276064427584e5169e0f1427644198646232447743e1821e1062149c209167a00d459b8039006e00a459c84c7166e0f8442f89e70c662ecc14984b10646232447743e19766123a1e7cb3d022610dc3f843978d921afa15dc66f0ce61992149c0f901fa))) (q (ReplayFast.packedGroup 6 0x331238eccc119b109b67fb826c8e1f3fd413642e59fee3fea166cff51ff5090e1218d7c8583090c6bd42998486002c6c0425d8532358a121c70f05820b94166825d048634b2387c2991ad11c1614c8d6484db3fe413644459fd6111222fcfdb08bd1c0e7ec845e8c373f5c30d47019faa186a148cfb105211bfe7d782908b533eb42d446fd9f5616a22c3cfa90b0d1bee7d385868df33da42c7c6f71ead0bb679a82ec85d73ccc17545059e6214142c78f3e8a0b14147a646f78dea1bdc795858f1e751bde2828f488deb3c54379cf010de33bac377ced70dd33b04373ceab0dbf3a5436ec58b1d010b8e72782e28c0f394417142e19c960b82165ce490595164e72382ca8b23390c164458b85ce16442c98e410b16395a2c9c5931ccd16462c88e7484eb384413a42bd9c1e0af2150ce0d0541165e704829a85cf1b6c17385971c0e181c70b45978b2e389236dcdf10db3377436bcdc70da336c435fcd9d0d7b361c167cd71058708bc6ae42b19a020902117c58d045e0b3c1618d2319fe0ac2117c22f1aa1163667582ef9982335210acc5304290a96628821484db0bbc13682a5200909b6136900c85df0bbc2c682a520051636136900a85230a447e2858d1f750a461488fce8b5316a47e1858d1f7116a61488fcc8b0f161c7e0858d1f6d161e1488fca85db0bb42c78f4285db14147a842eb85d6163c7a042eb8a0a3d3a174c2e90b1e3cf2174c5051e950b8e17182e90b16397a174c5931cdd0b8e2c88e7c85c30b84171858b1cb90b8e2c98e6c85c3164473d42cb85960b842c58e5a85c3164c73542cb8b2239e2164c2c90596162c72c42cb8b2639a2164c5911ced09d613a82c90c0e387a164c5971c590af617682bd0c0e387215ec5971c550a8617582a10c0e386a150c5971c510a6e174829b0c0e386214dc5971c4d0a6614c82e304ba34a41654299845e3552120c24105c20b2415e8d24848308bc6a942158542161c120829b042a0a642d445e593ce2ce22bec7f70ff61ff43fc81df0af615f22b4c5ab084207442d985688bbf078c2f285de8d77078c03a806e8d730fdc2e4439b94da0e6a208c3e9082115fe3c0857e8acf078c2b346b783c618bc2b34513968a0d3c28d85128d6b07842b4439783d20e5a213c1e3013201ba0f7c1e3084d046e0f789b713dd02860f48159026a046a004c009014102d605a8b3885272cdc31a82928d67078c0b746b188722d0a218c43116710a2e13b828a8677096419d43bb87722e8c1dd43b780a6018c1db4665966e19945eb83128d5f09245c3824c8c5b17c40f58819137a18b2356c87300122a1c4f28b28817307ac05c46ab8ee62cea288c5111689142e2858b448d53144c5a2449189222d0a353c7f116791a8e3f68b3c8d371fbc59e4699800e21fa342c77516751a0e000888c8d03283c5a0467f83ea2c2a33ec005118915960fb8564819b033459b46638cc62cda330c661166d19ee3328b368cf307ac316429582760a52153c001054d174600185d08cef07bc4f7447f88fe2d02339c1e90235140e0f1806e81a3034459b40c981922cda019c1e1006506460c88b3a85e300141784487890e2d0223ec47d1681120e2418b40890312045a04485890a2d02249c4931685126e24d8b42893312645a14497892e2d0a0f9c1f30a0506360c68b3a8ce307a435f4217842e2cf214bc007052d086e10d8b3c8cdf28445a0466b94262d02334ca151681199e0fb8b208caf2b045a24651958a2d12326c0091651192e55e8b448c93282c5a04647958e2d12322cac31689190e55f8b448a1b14345a246418d022ce231fc1e30bbd18f63428b388c5719ec59c46298d062ce2313c67d167115ae33f8b38895f00242b544a9895212bc5a742bf8e1a29b43a342a38f0629c43a3425d857e0a8c6828d07040a339c6768cd7197e0972151c2a30c4e18a41518cbf04ba336466082a10b0e090414d82150b520a646288b6518a518a61518cd319ae32fc12e462799a2335c65f825c84133bf41048efe8c4b2d0c2a58b4302720a72311c40507cd18866c187851b09187e1a5833907090e8e1d18b408c3b00242b5459583c2232c2da85948b5316a4632445f88be3f8a30dc45f1fc10a8e1518cf28483090464845878b0e3282180c2fd06022a0c52946198ee22cea30bc1b10b05080e0ff8b7f04050cf6753833d1d51160e0f183570b0518566ec87ff1bb5184e77e89a51dfd18466ec88051bb5183600281dc8c0f385413b8e128bf7379c6f48dd91bb637345ca8dc48bf33a9c4958ea88bef027c04c85f58fd22cf22f1cb45147a290455f45dd967a152c04982128bb72cf410d82130932015420c45b98b722ce22ecca670ae5175e19c85d586960fdc1c145d389322e8c24b45cf8be2274c2e6c3230afa077a0c9c1931675172e56a8acf16a117261a583e88b8f0fa45d383e28b8b2d0415c852f08fd170e4d0899d16a1170659b80d116c603322dfc54b0425088659e8221043516f659e860f06cd16ee468859d11d916ae389871903a109de13b8b3d10e22ce226cc60f0cf5105e20b8b44892b1c9c39481d0855312545a1429d89f21362135c1e10b2908fe391871d03a1081e4648a6511e901a6034809d039d04f61e283c1169d002e2d585bb040e04f41218d2f047e002c65f829d198e0aa41028cda80170aa4102826b19be) (q (ReplayFast.packedGroup 6 0x2d0c43a82df0a9a0aea360c5ab0d8124ee4fd831692730404401840f02362d4249bcdd9101a376a497c40f023524665188a330c8500ae5a184fd093200ac13488748fa71f4c1cb81d091171d8437b87631115231678f82eb1ebe1db446288dc921f1a6c08b85f4921b29fc004490b8646103c34989098c06189a483ca6d14a923e64b480d10d4219da093cb4113e2228c532812691770b642484899968621d45a782a907160e2218bc8950d0502ce4598b3d15e6241c48488b3167a2bcc2f28413083a0eac1d38b390b7a22f4307813b062e1a6c44c899b115e06cc0ef8b4309220aa4448855b101a02cc56b890f0b6e2d0459d84a111f22d0c250850f0166096445d83a904d22d3c2b2846d03f20202484c3e907f5241e41583fb072206cc448853101020dfa480c4fd1675222e3b28f1f11ba222c7b948f988062d3c45d8269075109861308a6d04fd23ae1848305039d23a60dd81bd039d239e0d781b1039d238e48d8bfd123923862d6891a91bf29b428448dd96863df4233876f1f123e7443b48db9c7a130471f454f8a9e2d0a46ccf27081a3ca2452ce3d114a38fa43ac4a110e900ae5a18a8309fa124404d81cf005a00ac0c548c59ee63d9c4f888a3142d230e0af8161073629b45518a5891832d044f88a650da60e8a45fc25f04ae2d3a360c6c10ce122f6579860f0b7a045c34d48bb82be05841cd8a6d11732a5c52c48918c8a303c32b47f78fee2242453c8a7168522ce5a288b30a1614fc5a148b783be173444e88b5979a23ca459c1b3168922ae2f2891b0b6e2ce2085c8a3040d021604285f30191041667e8cfb020a042c0ee48a98ce20742453c2d905751b0e0e886c30ce1228625c855c91332cf434d87fb0ff2077c18b8893915e266a448c7fd16a1223677a8f0a80e301c4281488b85d63d7a072c15f048d037e07280df0c4d222619181df115e2482443c3fb07c9221644f88f081cf1d0c0738748910716ac52a488194e60c8215fc2bf10ff2f843a2487d82be2cea43dc21107350f6e1ed81dc90f33ef427e8fbe90ef1bfc37e84450e020b34269870e90eb127c5a748718ff6077a272c4e5168521b613d8b4e90d70fa45d483e490cf1c1c38581d090af36dc6e6484b90962ff442b48658b46215242bc5af1506247242aca6d10a723bc5fb88f0909716bc541891a90731fec34d482d8646077c44f820689cb127c272849890570fec1f4412787aa049c33448278b4623bc0768744904b04b408c86a681d3299445188ed01d223d2228c5a10d161142411cb390d12181432048218a42143240ec5a514e623b240cc60b0c7d138627084ce900b2cdc4e885a5166e17cc42486628a672104402450f8a66143a40acb370d1217b418e464d94fe1932408ca7914c22972403c83d100b1c2441b480182d62d423ffc2b707860e0a3fac16502ce0a023f9c323100e1dd23f8c59b04d51c6e38f871b03a11fbe04f862a8fdb224c45686828fd72cec53e87830d551fa613882528fcf245c48d814b0aad1f9638a871103a11f8e2ce826a8fc310fc21e81ce88af27fc5a2845716851f7e4f884170a7e2d0a0f7c35f03dd1f5e5a086690cd6227c36981de829f19ac0a783d48fa7225c34147cf907a1f3638b8836832f065c0ce83388f9709640d382528bfb17f42ef47c995b2190a3e3cb710701087659e821b16f208723e2c5210a62190a3e0c71714ce297a3dfc2d9054d1eee42f8b3c8f670abc15347a58a661e86040837a8f3f1c5c53685728f23239c47483d485770aec5a141ef813201d40f74531891e14c45a045d98e2e17623c7cb4515ae27c432147898c7218fa3bcc30d061e073a3bbc9f713f207423bac40f10020c8a38ec9f70df322c434146f79e1614ea37acb430a9604dc24846f39ed63e1a378cf6b1f010ba67ac8f2d05d11bbe7818f168ddb3b6477946e99db23bb2373cead1d850a6e14d8e968dbf3a0c74b45979d063a72165c597059516462cb85908dbb377c6f946db9bbe37e236cc2c31b911b5e6d98dc88da336cc6e742b18562367a35fcd5f1af106560ca8d728d7b357c6b9458f8b1e3e5c37c8f7e8b1f163c37c8f828b1f163c35e86f71eb5163e2c78f6c8d7b1af417486f51e5d1af635e86f31e311af62c686f11e0916362c586ef1ddd162e2c586e91db5162e17386e71d890b9e16486df1d5d0b2614d86dd1d310a6e2c5829b05920b9c722458b8b163a1214dc55f05361b6c705455f8aa61b646fa4553859e1b5c6f042cf85861b446e542c385861afc6da42c385621af46d042b1845e0b3c6c5422f832a0b0c6ba4195856208bc6b04007908e001c0ca406f83c601dc0de806e82df253c2f381e30f62182c0b7445f96361bb21a4cb1914590b1e2a982c685df157c1a4428d8abe0a32107c20f0e3909061078ced0482163468142b1841e0ac41778cee85230a4422f470385221c0a37fc6ff0e051dce7c68fa28ee33e3c7d0476f9f1a3e823b6cf611ef11d967b08f768ec73c8c17647619df63c423afcef91e211d7677d8f0e8eb73be478747599d9e3b9a3abcea31d711d567528eb88ea73a8c75d473f9d4a3aea39ec2e31d1d181e3038e8e84eb37fc13a473b9c0209d239ccdd71bd51cde6ea8dea8e6b375c6f6472d9b5636fa394cdad1b810a6614c8d968e4f0a646ca400b9b2a002c6bf471d99da0ac2107c71d041e) (ReplayFast.packedGroup 6 0x9d439e87570a2e1d6c3b187650312236c76a8f6516823c9c2608a0106f63e4c0e4876f1bb221dc6f38f9d1bf625947c44189831211c4145829711e1041e0408b430cd60f54260837b070214b40e4838b057612dc2568339027a09a408342c583662242103ca65040d0a5e2d385a50191062639587310e660624478419d9ade0b046c98d771ab60972083c19d020e0a5a103c8f11796081a146c2591682299445989f10746228c59e8af115d602441fd83e9167217941f281b3035e06c43218779161a070c0e98471051623c42d385a501920202078caf115d62ce42f28a830b6e22ac07883230c86180c58686270d26103a145cb391206242a0e9c72b0e621ccc0c4885283870bfc17d88e683130c8c207869310061a6207fc5b7031206144bb89168123069c5a08a6507f60fa420e88b313e20f9407f8ad7091e0964040837f06f60e341c583c30982025c18a88e7051e00b401482c50496034c146809105160aec51386cf0cdd03fe59e80cf168229941fd83e9167222cc4f8886b0bca026c0938a830dc616dc4558917036622443218af115d62c345a1840f0eea153416f878709f618643bd8609057608fc0408a2701fe19a20e0c2a50b4e0852078c1c103862a9c3bc8a5c813722cc4c688c511662d0c2a6825903da2cec1fd83e9083a104c1f289710662263c0f68b3b11662cf45a1854d07f623144b88331020a21ac2fc84fd10f2096470183e9167222f47748d6f19ce10742098dc31d260f947938cbf1ea6366c7898ebf1bde22940d9895f1fa224642f182c11f4a0a640e9895f1ade0b0414c81b31fa2229459d8b3d16861534198886b0bf221e412c8e0307d22ce445e81ed083a104c6e18e9307ca3d4c6cd8f131bde000417d809b114e39fc24884a702760edc0b0816d1ab6360c12e8d911aee369c6c687291b4636f46e8873504ea1cf43ab80f11ece1b0c092812904ce00c404043b7827639fc4af8d6f05820a640d98fd1114a17e459e8b430a9a2cec43c82591c0622f46e18d9b1bde092c134817510ea360c2958565076e3644237846d1b4e356c7b3872904ba35dc6c68da31b7a374439a82750e7a1d5c36187f9101207e404041d391ce078401682ff0052092c73f82a504d2083c4c087051b5e35dc3968d931b4e36ec6e8873504ea1cf43ab89851b1a368c6db8dcd1bd237ec15e82e11d163a7c75a8ecb0eb2074c4528809025a3764078898a83a7074c4528b3d168621e445e8ee91ea63afc6ed898b167a2d0c2a689f101e204645df84fb0576182416f87d2931f25cc0ee852f010212241bd838b055e0aec473846b00521594069810710e926360d988909317378c7b38df71313222c1508ec70b263ac44c3ce871d3526166c187931b09222e5a1820d111503c64f888a301e11b0e5a1820d1c062cf445e8ee91b863c9c6ed84fb1bce18246fd82bd05c23a2c74f8eb51d961d644c281ed03aa1b0c4c18030930b36bc6db8dcd1bc637dc15085931d0e3a6c7588ec711173b8c77a888a930716cc35a49719686153459c8b3b168227c453281b30c8628fc4b88b41114e289c367866a92e3239c0f086cf16822cf433583d5025a046444b84fb0ce218240e848c587f60f9446282ff05f6239a462c9831676096445983fb10d6230c1258269168615341f48b3919ce10742098e9307ca3c4c4b888c516762cf45a1854d06620fa459c88bd083a104c1f28001012e026c4538875076e14a4040837a918b239c014830f127a3e9415281ed16762cf45a1854d117a3ba42fc88c31cfe25c4198810504b2092c1348879041a380c6b78dc31e4e32fc7a98d9b1d7e37bc45281b312be3f44160820f05321c146bb8d931b4e1ca44c08daf1b76374439a82750e7a1d5c53681d310120494094812d1bb236146f38d8d1bf6368c15e8db705c237347458de31d3e37dc75a82a11d96164c3ac8e871d363ac47638ee31dea1d8437b87631189260e45983fb07ca2cec12c88c3049609a44c1830f14da11c24c1c8e71686153459d83e9083a104c1f2830d114e11c45328b4110ea29bc2958564927b14bc04088dd89120dec1c582bb10ea11ac2b241d394da22947018d9b1ade257c16087051aee364c6d38dbb05321ca46e18dd10e6a09d439e8757167a2d0c2a68b3b10f2083445e8ee91e4e3d4c75f8ddb1bce37ec15e82e11d163a7c75a8ecb0eb2074c29585651ab61af46c78da31b6e37346f18df70542164c7438e9b1d623b1c7718ef50ec21bdc3b18f1f05d63d7c3b688dd1ee63d9c4f888a30d9e11bc50b82bb02320b7c27d893b0c1216aa0e9cb3d1686153449e893b0b56182435b8415019204ec0e981c709ca22624c0c7f903aa0324366897b90920a221dbc1ed167a2d0c2a685ab0c121adc0408031819a03241db803103b925c659d8b430a9a2d0409389f114ca020436783d50cd61304513897092f33e445138f9292ef0b7c2484975819a00c4064497380fa0f1c244497185760e2c1c043d79dfa0f5c77f484b9252212a4b4c67716a125967b982bd1ebe0b841758e8b1e3e3a7c7858eb51dea3b2c770495f9a42048c68f46c384de1b0a2a7c54f0a8222424accb4305522e8424c49578d9a1e4c3a449559ede3e1243fc87f0e8d254e166870e8f1b360c3c68d8492a3153429f8890929736bc6db48b99172295a4a2c51d0a29250e4948864927b)))) (q (q (ReplayFast.packedGroup 6 0x11e00c8047006515be27584ce8a6318243594509966e21242d2840089cb106c54188aa895b2a0c59d448f94da107a236ca730daa0f7a1c6c5a514da16ac08e42d7950616dc48b414d91de053447642cb8e1a05a2162c2d7054d0b0659c860f08690a3620c839e80e3023c038428b8d2a1a4c5a8427f860e090620d83e283ef16b459c41ed864622140ef408b89221264169808b03b9072e59d877d0dc60a0a0e3c323116d070619181df113e23d20cec8b511e905f62a0851482d31df4366827f179a1d2a07fc4d1169d039613880e4800f096400340b38efa077a048c77f0d5500c61c6838b057500ae7ce8f9f08ce3dec7c2400b85fe0bec474400787f60f9445980070d5e092459d84cd0e1a2a0c5368470800f069c1fd800707ca22cc59d81af036229b43bc8508800f0fec1f281c300562cf41fd83e9167202442f288b31d7e03fc5418a7f14f22d0c27e80b3168621e443585f91cfe370c59e83e919ce2ce47018e9307ca3c9c0e08cbf1ea6366c06788bd03a63ba45368985001606740f68d9b1ea632fc0e08f2707ca21ac7498e0307d2339c73f85f9168621e40e98ee9130a002c29887ff14da033c59c81690a9a1e9404084c1052e1224478845b071624940be803101de1dd4003419d8f4a02042608297091223c422d838d071605f424887f3058902ce1a48a6d016629b41fd8a7f00562cf41f485e511662b4c566828b058102ce4b985310ffe077400180b30f4a02042608297091223c41c6838b12060c8c236803081ff00ac59e83fb07d22ce404885e507ca22cc07f88b307f621ac0158fbf0bf239fc6e18b3d07d2339c59c8e0301223a4c2f283e51e4e070465f8f531b363c4c6f788bd1dd229b44c281cb121e18240d981af0362257c7e88779020e1c9c7d288df11721c146b7819d0e3216ac6bb8da704de00046c6872911ce368c0148dbd1ba21cd413a81d31bce37ec15e86070eae07dc3d2808109820a5c06480d30d0623c422d8b7b11fa19542b540ff94da072c486828d11660fec1f485e510d624345368fbf0bf239fc0158dc319ce2ce470180911d260f9479381c1197e3d4c6cd8f131d7e37bc4528ad715ba2b4c5668f671b5e06cc0d781b112be3f443bc81071f4a237c45c87051ade06741218d771b4e0a643948dbb1ba21cd413a873d0eae356c35e8d8f1b4636dc6e68de91bf60af41708e8b1d3e3ad476587590482214c43282970e5e02cc0e38d851dd2376401b80ff11161b5c6fb8ec70dba0a8475882cb130d0a363d2808109820a5c22d88f102fa0c8c1208603051911b63018434882b3e147cc43b79b06068c6c24349968604bc252839e858b04ec353400b9ade002c7898def114a2b5c56e8f671b5e06cc0d781b112be1cb47e88779020e067439b8fa50e0a369c13a8d771b761cf46c68dd10eae368c6f38db71bf6373415e8de305c237dc74582a11d3e164c75a8e871d963a6c3ac888b1d623b1a146c80b0d35090659e8323081e180c401869a81ff370c59e8de31bca37646ed86d701fe203c406877481ff00dc45580fe841f081447841f78bf239fc75f88a515ae2b741708f671b5e3a2c6db8e9f1b9a3ad46f18ecb1bee1d644c441d39bb220246ed41cb95222a4c52e830d061e239a015c3fb07d22ce443585e507ca22cc0e583fb07ca070c01541cb96762a0c45585b7122e2ce459d85b715062cf42f281cb16761c3429e41cb8646156c3018627168604042a682df082a04ec24884c311bd03fe6b786bc81e3137404dc5290ac900ae5368b3d07f60fa46738b39083a104c048886b0bca0f940e088b3197e3c4c0d981af0362257c4488779020e2bc45758b430a9a03fc04d80f103962cf459c83230516240c30181f70c4e00ac080828c83970b042978081052e0dec26088f081e317940d98891167a03fc5a1854d1f4a2bac5788def118611c4125826901e22d0c0e581d703aa0a5c46e8853167a0c8c49389250af2180c2f884150276139444c81f703a6083c5a840f19b5e24f47018d9b12be06746d38dbb0e0a090c14c87291b86374439a82751ade35dc2fc8e7f1d263c9c452873d0eae03c414b808081e322943898891167a2d0c2a6887915e63ba45758af11fa217e473f8dc31ea6366c75f88530646248c49381eb0c0624dc0788de71b1a37ec6d182bd1b6e0b846e68e8b1bc63a7c6fb8eb505423b2c2c987591d0e3a6c7588ec711163d9c4f888a30f1e116c586857b03a6200c50b8415177e0a541208a288583214c14b8080851b04ec20a424186921baa107c8450fa903fe5a1854d150603fc46183a8841b3b74103cef11e0d08161028b3c81ff03fc5a14205864615e401341898c1217d2083c20f040a0902078cb431b0636140ba81790346106424c409184b202444598b4107f60f943578249167613343928a830add02460d38091168229941fd83e9167217941f288b3167a03c456b848f04b2070c040837b0982025c47380290192034c5bd82070646180c32086550c9e116a078c8b3058a096414688db0a763b544598b3d16860fec1f483e510d62d044f88a65012203c459d88791ade15341068af31dd23df45788aeb1b8617e459c841d1eca3a4c2f28f271ea6366c7898ebf1bde380c0d981af0362257c0e180811fa2190c3bc82c11cfe2c347d28299020e1b546d7872d033a369c6dd8dd10e6a) (q (ReplayFast.packedGroup 6 0xa8615085929313090c6c9476d93121db2282c9891ee90b8e2828f031e390b8617088db05c63a424c5c2e11d1924061708e8a8a0b14144c542eb9e420baa428ca89120109961328851166d022e0458b428973030c25c4995818a27ec4ca4a2f84b2239c126490b8c66242a516c25902be1fa23efc4570fbd1e8629787a080132a0400447878f0e2cf249dc41b05ea0faa45ec8bd16791eae467893a8e3b253438e45eb8f5617ac3c447b3887a0b643d94327966e0fec19349bb8a1e2b9248cc8d1123116562d889ba8ab316742ca44b39f223e4c2ac84b2880f06f41af84268313062459e40f1880e03c2156c43d06b60b6415647978f2e361235fc7050d7d0b6e1a582da945729b40a64a29914629944764a278bca0fa250fcaf30c8928763d6864291e716844794a1995ae2d1250acf1f05d5015e2db836e8067057402b8032942709bc3254a0d941a2d12508ca6d141f16944764a0d92822b74505c7a90cdd281e37286cb0ce124662d889188e4716c43914a059676281416b489191222d12502c8b10c0d1a163c0868494072d040788b4f10ea136c243417d837e05f20ffc25903fd111e2238449039d276e4ed8b408ac7074413b8271167616c411f853d0ac527fe451881c93ef1d8c3b2405180a201540ff428f89820a3a4facf0713df262c78d850493db28747c940659b0608f46c240619b0606946c2405f80be01940ff405b80b601840ff40b38f0202ca4f5c85f106d27a609581de93cf008400f8105166e226459c488b91161bf24f0cea712563aa225cc4b911361a0a377cea717563aa2174c6ef05d114465a2850d176a144248dc5b71235277634d8be50d45276e36a8a6707a9275e2d288510e85275659e8dc30c2a271e6e68de2910b16944424873968613ac24b8ba31365002643980088743088c1d049c586aa12662908514815712440558498938737646ed8611101e2d4207fc4d501fd17ee6f485fb1383370c6e649bf889a1efa385c5b50e1616662cc826a937b074c49b81de896712cc5a745958e1616524ddc70b0d6910de59e854b086d205e6ec88171bb526e64c48f72936f2d0c275849093672d0c2758498936312d45a149af856e07724d6c6b3000607724d5c11f03f5269e5368a5e90b729b447646a784ee1a9a3e3c5f91d610d661fd835910d5024659d885b0121138626884e08d1b27641a583ec8b030d2c20d868c85570d3415587c70b011176344845c8ad72ce42b58bd90c5101b60fd806d03fd269636a8a670e85201e431880693432d0426b85c4933f018402d81f8933b041c67347e38606221a38ac63b0e2a16cc3f14379933a0de245ac081116a14bc4cecbad06f5265e4e689d716a1265626087d30d05263e53e892711c51d8e394876285d31cbc39482e88df70a9437d45058e521412382c4ad0e09164646d85908b27236c2c94553895a08542a98df885c3236c170473d91b61cf212ec4ad04b9090e25682428b17085446d84ad0b163bb2164c4ad11b60854164429b842a12b446d829a8db312b410a86d8859f12b410a82ce8b1b085446d84ad0b190b9e10a84ad11b60b9c7614195842a12b40ca455f895a08542af498d842a12b42a98df2856312b410a82b0845f12b410a822e820f12b410a8106858712b410a82c31b9d1cb614c872c8dff0a9437f4291854a0a42381c2a50e0516a615285a88dfb0a9437e476d8e5e1db23b2c72f0ec90bae39482ea85db1ca479282ec93171cbc7ae49898e5e3d7a4c0c6350c6e07424bbc9d70ccd25c631a863704dd04de09b8672921720fc48549659682077420c82b70901257e0ac815d039d24f615c83f706960dea391c6310e4609aa48cc6310e461fc246cc16502ce073a40dc0351bcd15fe2bf859f0f02236240bc81b102e077a486c4cd1f49242e4318721106d0b7e16f8b4291fb251c4a481d091bb02b40ee48d997c61d12462c34b06721222461cb3707fe00ee01d80c887a7376411c8dda879b0f341e98b4e91732c5c35748b785f60bfc0e748b5810214bc1bc48b3968a1edc579864a8b930fec2e448ab84b21aba452c3fb0911226667e869119f5083676a853b0419093e0af8271049d222e7cf8f7d1f092216424874290f33e443598f9290ef0854256822f006e0ac43108d6e90cb2cec13888398272064a19ec33d1d3639fc74343cb87f60f2a3cbc7971b051c96222870109a61c920c4c85f0f6a06223e9c8c7119607423d2ca6d11051e1e3fd86030d451dee12c86ae8c47274459b8bb30c451dd64648a588e9712dc5a1473385fa0ffc212c42507cd1cc65328a5c8dd7179428c4299895a356c37582988e5f3d4c22b8f54895b347c0918d20854b2d0c7df88790959085610a85a705491ca67948f2711b21c9e4ec8b368e4b3ff413646eb84ba090a361cb4305ba13a4248404981ee03cc315401980920064019429d853a2d0a359ca27144a077a27ec4fd09d6295a34ac15f02c22952349c9730ffe0772347c4fd09d62972346c3fb07dd0b6e16e841b07790afe38682be858b0a9c16282db1506245a071c1d10b561b1c07340db81c603ac31340d981b6036431540e18c820384315466f968a2bcc4484451966e1a2c2d0845117aa19ea327cb3d0c0620e230cc68d0d1e2d42228c451166d123659c81df0b5a1232303cb3b150616dc11f87e68bc72ce434486030c81) (ReplayFast.packedGroup 6 0x370c4ea8dcd16492d2677889f4968f2b5c5644b3f9bee0a8216accd1166e2ce467388990db10a9e16a82a68abf157c2c84b358b4223ba599c55d1681072e59d885d03952b0e3be86cf0e8d18e65618b3a84d72a1c0e885b304d517f638b898c8a6f18e42fe432f8a6e0cba58dc4030ac91b9e2018b4e8dbf1b7c3734afd84ee001a566c41315f928765a28add1439281659d8b390b6e2f744f18acd0c5e2812566c6050c4d201e58b8806951f2b3444849a792a607424c6c8c9134d26261388b3c8f9b1edc3e6495383c215a2490c6e50ce1236e2d28a6d0239120e2418b4086170d74185466588ba1992303c6c90ad114d62f28b39167608fc2db8869086214d430184210c0d226e2f2848c8df3226c37c47258b521c922c3c2910c36161a2f1ca651192297a246c5e3091914c62f485308c7b0354067845d0c7a2f442f142399bb208e46ed441786ba105a410cb4506aa208243bc1eb03bd1fc61a582f6858b0a041f1405b80b60b1214dc29b0dcd1e9e48e8bd112411cbe2d987f08e531e9c298470184d2092a2c7c2e90a75161e18e84d312a512b638084d2854b2c6c65f8876842b2a3c58d8cbf13120a94256872f0e52236c10a858f0b0d1b9e54786e68aa732fc58d85528eb32a3c3ac4517951e145a2c5ca8f197e2c6c4c4858a853732fc58d829a8db332fc58d86d8859f32fc58d82ce8b1b2a3c58d8cbf131216320caccbf0329157e65f8b1b0abd1cb665f8b1b13190ac665f8b1b056108be65f822e820f32fc0834037963600da161cb1b197e0b0a222cb1b0e590a6658d82991b56370218ec31d0889134e18e84d296632a3c7634b2f9636369a596cb1b1b452cae5478eca80e7023c03985029653143c28e86428a031c845328b1713e223242804641804a19022a8c9e30b66245a197c551065e103a438c7f910e10b9e4f182d685932c6c5478cbf05921b9c2fd82e68e4b0c743818724964f00d46e146b38e9607ac3594b259bca36bc36b4a5594ce1c5c52a4b238e96124a4dbc54b136d1b2e3658800846308c45a746ab967616dc54186aa8db71b6c1504b21823e07ea58fca6513e22952398cb3d02720872377c9f10e6117ee3778e92863b2d0c7f2854d1fcd06666e985fa832f065c0cc813c86270c745e58312963b027c31e4239847208d40ee45118366144258dcd99036a366a40dcb3d1b8a374440d4b0387fe0f92243cb451606142a241c48716fe120a58cc54312892c564dc8f8896231b742c8406f81320d440374b0b8dd20ba257cc40915f12c264ec83ec960f32fc59c8ce7113208ba4ceccbf13392b1e6dc8dcd158d2c164808e9e91a3233c46881d0928b11041ae89448cd32d04532866896072eec27a4ae588362b92580c15f0fd12bfe21581cd093a2cf257ec3f507cd2be615c88b481072d040ee82b7010526be4d7833915f2077257dc545095d2be620c82f095ef0a846f18df6811302240ee43b593de3dba1d9c3b3175a0ed2323c6470c95083610689ee8543262415045919312164215ec98905791cee4c4873a84eb262413a42c993120b2214dc98905350b9e4c482e68c8f2fbc3234437886e06ec59e4af5950608fc52f4aef961a2c4c30c449d84e2091a1dec139093901661de805907652ba629f854d0ca12b961fb834b07dd2b8e59b89d10b4a198a570cb4515ba250432b48378c6620fc41b436f818a030459d85b706dd12165a08121094a1212309c6131dd1252e6f385fb0c2a252a353c24b0a8e1a9a56fc3230b9a168c4294adb8a3a14fc1ae81b30a2907ee29781fa8e9726c43a581dc8d0b2cec2d78684959f360c3cd8d848a7b2cec2db88630a7924ce75389331d512b1e01a8de2935b1d2c4d649e981ce27a43a44ac59076210c5a84ac38b5e1e043554ac1800a077a403c7ad100d26b64d889ac957f02f406087070d921b945464abd93f20e5a4dbcb43027226da55dc16108452ab609d833e954704ec3384aa18f5e1ec40e84a9f86c2192a54ec50f0a36194254dcb3b04e2057c1b5406b843a088c0354a978d4a046a54ac7fd0d45262670282651c05090e4c48243152635da121c2431b212a4e6c18d851ade2e246b64a8f9d7e0d8475e485190a22d0a31bc6370fe12a363bb88a89517143c56b837e95131a5c34e81de82232cdc3198b3881eb03d408881d08f8b1f1429789f116811eee13b82530752069c3dd40a9814e02a41c040b1816202bc1c042f9966e0be40e749a5907a2692340cb410d022fe43354a878c7218ec0e840b9919a0f9202dc5e507c5014602d805f00a202e252eca5d17d2294a542c15f04a50a765a1829d09f20b74540cbb9092528fe1a5841b147d151e2a3824a947f0bd451f4a7d91ce09221b7cb3b047e0dba3f4c1a70fd129ee13b82710d351f3658b885f0c661f3253bcb17092a217c538c633106d29ae541841e948f096412444599352116235ac0bf0d69290e12c8248947f0fdc1f64a3b912e20720d0cb3913c60b020ccc19903420ce235ac5ab0d6928de6ec82351bb528ce1c08b71070528c656b89388a232d1428e8510910701b40ee473994ce220a39ac7390e6a37646ed8dd11b8a2e546e1480196822b641ea40fd8cf603f433141838306200249ccb450c862fcc323476d8c7218ec13740a1823e02823b2c80b1271176e2ed8b428ec71d8c3b642ed85da1db22c9c2ed0ec9))) (q (q (ReplayFast.packedGroup 6 0xee23c2cdb71036374c4a546c58f0a066c59d466985720e121dfc54b077d0b0e05e86c480b3106c16e805881eb19a45a04037933a1c146bb8b651b720b0c07a8036936f2d0c16c844d136d05a63848168976b07bc3bc48f3925223ca396cdc50e590a4e59b89d105252ec640187f2975f39fc5ca4b2f8276064a300c6010c7d1c9e22b843b171110162028726876f01e428140af9b0636143108b3b076e02ba595c7b70c952c9e1fd834b07c92c3e0d888aa957f06d445546db83461d12150c8e9093900de4ce87051aee2d9435e8037165636bc16782a1164e1b6a25cc8d109720742538c5a9082a2cbc7cd4a37946e04124f4ca731731198659b89d10b4a1982240c121094a12022fecb4515ae27a22dfc26f0bf9080659e81390b7d0146100805085cb218c299426389aa098c17249ff8b4a1d124f4c7770c8513b646484ec92cf217c3db89f8854f0d6c15348438a2e1d6a179c84305e521b6134886c8d3f33f434f8cfa92c7258c4b3819c874327444ff411d966e18cc420811d07410ed62d48f07076a1052332c9e90cd50e8659b88410cc901461d0805103b90ef62a582dd0779088e4e88222943f27442d2845a93f3210453849ed968229cc36489f90745271e5a287b7143d26ce0af84ce815f066c0ee40a7815e029a499cb410f33299c4f883d485e7273c17940a7814e124a19bc97507410bce5878ad30ccd09f64e8827c809f0774179804f066d10565a18f7d08ce10520adc16302b508ce11b823303b9170e09789b281bf27b47c8403f8b4e00fa06dc0df01b61d1a028c07b00a113666db89c7167d0fbe42f84d8844716941494201844608020adc15b039d09f62d28a6d11a223b2100c121040103b620d83ee81d71e6413e80eb01da170c55f493186c209023a9ce930eae1d4c7538ea912663a7c4988901137a2eb66f182bc8f7f1efc0e747fb8ff615c25d5c319065a0f925c7c901171d1b1637086c5151919ee59b85a10d1619ea5cec99d1739036659c885f01b12ea6307869a974b017c0ee4ba387ea104c1f44a978a5e2a5a542c8e715092e8675a875885ab334459b8b3919ce0b5444c858f962218542c4458b8b16163a5cfc5890db218545884b9d8d7e2d925ccc8a311d92e5e45188f6854f0c141534b959d2617e436f4b3388ae2cca5c9c3f510e9166e4e8859b08b52cce21d8b3292770ffc49d4b1b91ce291a11cc9bd000608e2172c52b163509b6172826c8c57182431549c5835a271231bc5b50c6d0bae78382ea96ff117418948a993163a7a38dc71b1151268e2f789a312f90a7e290834f053d122e0d9848a8f471e8c43887d4859b0b34387448b869e122a4eac9d5167d036659c860f13c60364135482190422ef45bf49f3916e0a1a286cbbd0a191be64f986f89723041c35e4b8f9d3e2e3675a8ada97170fdc1f24b7f86aa122a37dcf711f0a3e7c37e8291059a1bec3874b7396fe3b725b0cb110b2d068659c85b710d2068237dcb570df63e647cd8467165f3d943784b2d9cfe26b2595cdaf1b6e1b445b94b259162154a58ccef71e152afe2bd8676935b165c2fc85fe89a73e6426945899b5e0b3c5888b270e5908c66ec8ddb0b1208c23e6cf91135a3e4a27fc41b09fd18f631e8b388e5f21043e64631919618c4397473b818a1ee455f40a1887e06bc05042e18e760b8213ac27505c11cf639d873c95ff09d439e42e5863a0b92166c31d05991d66595875895cb2cac7714adb96563b82121c243165d0af66fe82bc958f363c596454d8a9a2d0a54bc3fb16c100960128b38945b0bd4572406b80d62cf24dac9b5168924fe0da8afe8df324fc37c49b7936e2d0a4e5c1ad16311ad621d8ada817702ec35a4995878e152c1a5841b01260b741df44b9817e12e23d9c0c313291eae0d38a2c8e53179c394431386262cda38ac9cb152d0e7e1cf8b428dbb232c38a4553928e1eaa1a6c34d0f6503d62a98b2481bb037407a45918dba1642116c0fb0645041667e8cfb045a0412396c72d0b21015610980550435205e6f186da8aa7205c563428786aa0a1a150c5530541204e40981de97132d0453288a307a9111e223850c97070fec181886a970300dc36846dd8db200d436e49b595422b822c3c6fd0df6161a103c20705d518b634b86030c5924b64e5892d13692dee5a2826f16f52dfe7438b76902f205c6f14103820625f2534cb4516d624e24bbc34b07ee0faa426cb0d14d221344bb4b7190d2001a29ac6090a69186e59d886916e110c659c88690861134e14886fb063a186c17284d304d917ae30485ea96f72d1458b8a1c936b26d433b48178c2a3712306cb7b0b2108b60028a88837f2d140df8486845737646ed8817045a08ac3064b7d8a0a3e225bdcb590db915ae2d6856a966309c413282508f8f1f1c5984b779d3617fa5bac8e704a52dce59280351bc52dc6372836e96df2d1421d85118a222d1220bcb450a7e105a5b6c1b304912dae4fd842b0a6209ba5b4cdfb05792d9e0e18424804b123422e802496cb36345964a5394ae302c52947bf916e1efa518cb4513e228c25b1c093043d17fe7588b308bbf17fc2ef4b618102187a5afc1ef16792d7601b8db896b7218c02b4b59806e1b5a31ec6030c792d5e30d84d296ab0d2c1f54b539d622cc476e4669914619a25a6c239000a26f2592cdb916492d2e0028584964b) (ReplayFast.packedGroup 6 0x12fc258808f08fd0a8e59b83fb0f42020412c81ff056e0cda028cb3712ea014209fc2651082093205ac09f0869023e260845a80972a0c4c6400983462d042808b4113e229b40d1894f129a012c00486c911a22bd2004c133009a2cf41b081a7011e012c4a6894f034608fc5a08a6d166e169456189f11812275c13383730546151c09f884f121a2ce425884df0bca002405a8a6d159613b205ac3d50cd6053c22e80b30c0a116405a84330cf2297c0bd88d712d1012e5a08361009a2cf40d3808f166e3e94536894d129e068c11f804b061e13342a383db1671012e7d2804d167a069c0728a41149e2a645898b0d156204cc1b0808f166e1694536894d129e068c11f8c090962137c40e814d11de17940258265049a09dc59c83b90ac61b2455e874f04cd012e11f8a6d166e1694561857f06e61d140ef8a010f061dfc02584590cfe13b21edc60713ad023e0478a4281b7068c0268b3d129e0d847d283db166e023c44388cd061a0c3c47483f903463e941ed8b3706b20d84443830f009a2cf4186882b0bca023c542899101b623a452143f997822c5c52343db834629b44a6894f047e02a42d281d111a21c8c59c405b9f4a0c34157805a87b32c5c48543d79f323f4439243b9967210d4302855687632d0c24d8b85092d0eb65a089f117910e3653685a5098d068e7d281a3060e106c26f43678b5629b405441a39676013459e81a304e23e940af83a8847724a42e841fd8f361d120d2c3f907e221d20d1c94f129a013459e8b3b03463e945a184eb03fa06947d28b3b009a2cf459c86dd016e1b241c387ab166d06960d28b3d1676068c1388b3916863e9421c852f167613ac53684951192278c11d8387108216941c6815f02461d1436d818b0d8a1e6c2dc896503d60db211dcb3d1f4a2cec3d58b36834b09c40d241fd9f4a2cec0268b3d16822ce436e80b70f561b241c38b36834b057c0c941a382722d0a0cdc5411389052e77f83d707b504ce1b08fa505ed049659c845d03be181431440db967216c431d84ee81070ae43d0404d93260132031cb41166e0fec1938259010214bc4ba88a5090a018c04140d98292052c47840a98d8e2212047c90d110d0136047804d01b202dc13b8b3b0dca2a0c1b78b38811f023c0268b3b01b202dc4a7826f129a10ac28c823f1242048c05483ad0c2d02a605483a9162e29b44648af481533e9425f88d909961cec5a0852f176d023e0268b3b1f4a233418382e71671013606c80b703d2253c137894d08563e945a1894118120d840af80db119a0c1c186830f097a132417e8779033601340cd8fa501b60c1c06c80b703d21de426488cd02be2d0c275894d085625046048361034a04ec08786e1021208ec0478579064629ec59781eb03162f6c2dc80a910920dca054cb3707f601dc5138917146a02a40ee86c50e920ee43a3408f81b202dc0d28109021e3e9406d8307119a0d840478fa5168613ac0af80db119a0c1c0cd81a50276036405b823b0212043c0f487790992253c137894d0856250460483610b72062c53d81f7167221c43d38a41146a21cc4bf81250982227c5a08a9d0582221459b41259002129c33e408f923e238c2f28a351056221459b404d91ce185c03c85ab013e023c026813b027219c45f083670d46048c2a883a9024a04cc59b8b1710c22f240fe83970b7e203c406847f14f2265c1ec404d8c2e027c7d285ab02be13ac21583b100062f6c5f08bed021216e40c8804d03460c9c53682668763185c04f8fa511ce16ac0af84eb04de10ac1d8807911ce0fec5878259162e2f24054888287632cdc45e8fa509d60ec405548bd83ba29b42d288bd17c22ce4084872f13ae092245ec19307521b14420874487b30c8c260819c811f023c30b40a9816202a424b42c187f601dc1bd423b8c1e2ce20d2c0d9016e253c137894d08560cfa0cdcfa501b60c1c46682e71671036e1b080db110e2cdc0d040db86c23e944438b3702be2d0c27580d9016e25342158c0905ee14641f285e507f210141f88bef04ee09ec134827105822ce42de88bd0b72183c09d810f021229ec0c88a6d0b4a036c13381a50346066c5a7852704762fc40f583d903b92fc60ef88c902992fbe7d28b3702be2ce439783a88d831b843604beb80fe07f2597c865165e1a8a416c32311922cd441644a9979623c21ecc4a907b20eac1c44be991d2091a542c5b515060f422a8c259150903660f080bd1f4a253c604894d1672183c5f488cd060e0c342a882e70b66278c5228b3b123e18c406c8929166e2afc5f68a2e97d3137c59c83611f4a2fa45228bea97db2ce44f1827704e2156c487836c97d7221c3188b3697d32ce420d8be391aa15425f0c27704e20d9a5efc4c107012f6e0c9802f03152f6621d8b4297af01fc1e3837e916722cc5a24bd59186073a5e9c9f114a9271e5a086d515b2053a459c9c7181a22ca5e7cad90cad2f3636a8ad90cd506fe5a2835d037d241e38b89068ec33bdc3b089f70ede1bfc13684ad0dfa3e747c489b9142a14ec7854bc98a1e1484328451f94ca147a5e3c8fb11ed2f160d9852100d92f0e1b58193005e022a01bc037167d2f061378a6d14d52efe1e980ae8b872d0c0ee84190b852ef678489ee977713045194bb7855e11fa4a5c6d510011c6e15d82a9167604ec38d43b984ca0a5a029c06300a6)) (q (ReplayFast.packedGroup 6 0x1eb43d887af114606d43d48b3d01d209f459b815111462b6436a89f1142e0b7c5c481531485055625c85bb04b2274c2a38425099a237a0a9cb3b1686129c46f8b43087213141d841518f5a1ec43d788d10f522cf40da80e5163e096445c410381320802074c70d04222cec138824681cf23241d08b3701ce274c08180e715b2031c1d08153114627c419088a30daa285c0ab88e502a227244e78b3701d2055436a85f10faa20f44228b51168605ac32b835506821c9c57e415583be28842bd88450975040e4298259052e0202074c15702a205ec09688130af5039e56c80c70742054c45186d513e2285c0748b99033a0544073812d03be17c408140e791462b6436a89f1142e031c0738087166e0fec12c829682a727c45898ac90c862bc40c08b3d0f82297c20f8abb1675039e0ab897d0faa05dc0a9832a818f031c4a389490b5627c453388c914b22b6436a81f11146285c0aa82a901ce1ce4589857706422a0c59d842f065e15f459e827104b2069c126442f818e251c4a485ab13e2299c4648a5915062cec56c86d503e2228c50b815501ce1ce45898ab104b222e422685f10faa07540d38845167a15a44e9842f0af618b459c4569973211da226c0e7128e031c4a489f111921ce42d58a6714b22a0c59d8ab115b2096445c81f111460c8436a8a1702aa2c4c22688a306421b544e9895b0faa075442282970af628840f6444d838e16ec226447787f60a5a226c119151907c61b080c7055223244a389490b5627c45338a5901ce2c0c17f82fb15062cec47388aa826b04d41cf40e7818e251c4a489f111921ce45898ab10b56299c52c857706c21b5459b884912f60e8459c844d05fe070c5d385690aea2a0c0f48b3b116e22e41f481f10bca039c2038b3d0ffa21c43fb8aef125911364648361166e0e841f283f6866b09c410042a9818e27c458b85d88307239c52140c786c2031c17e83e507ee031e59c80c7128e29cc1a18183036a2ac43d48aa1156e2cf446580e514d62cea0c1c8a314e62d0c4a3836112921b540c1830d05b211344df8425080a116c2ce88fd0eee27b423b83351676219c5038a8d167a04ec2a582a88307031c0c188d90b36031c0c188d9128e252433082590a8d198659e873b03a2078412c8a7c8b372cec19a81e104b229f21a1cb37100a21242f98bdd0cc10cd65a188a314e6252436a8ad911fa1ddc4f68a170872129c556887283070d8406388a314e62ce44a389490306166c2d9859d1196116c42989d3068a2c3c59d8867066a2b0c59d4335866a2ce443486f906850cd60f78b3c8307031c47e89490eee251c5878b3b10ce281c5af40c796720d843d1827f13e225244a387e50f5a2d0c36a8ad90cfe29cc45182f30dba0e8c50b88fd151a10e4253813b02320e7c43988511676218c50385b70fd618e459e80910a961c6c16f83d1066a277c1a283e30306233406381c08f472d0c59b8b170daa1eb441e8ad90be60c444a489470fca2ce441e87ad0c661d3c41b82e5167a09dc59d81a70e611e562ce89e8818f1eb43ca86d514e60e8c41e8ad90be2035406387a3167a2acc4e588c914a91e5658b852288db1694236477b930a21dc057476183661dea3a7c7b713d51d2638b870d0422127459d45658e1a084438b8b3b04e2094212fc25f0ac91b864f886e084131c34059887e82970824001814a8e4b016c09781dc8ccb2d0436a8a670ce216ac332472387f6231238fc08117891be64918323151224222fecb45128e17f2370cad907b51b161378b448d830bf44d9467f85fa2c0a31dca730c75044621283fb022119f649488e0851b2d0c21c828c8ce32d0436a8a67029d19b613b88690435085e04f860f042d108e4af8422862f1f4c18b466786962f5a31dc94b168118de12c88e704a118a676e87608c0f27bc29d8f068c0b2bcc302450d91a61be227acb450a1a13d2302c94113e22d1a300c13b027217d2288c9d10b4a29cc5cb4441968a110428845e1913a23da2dfcb1704de241a20bcb450896105a2d8cb3b09d620e2254c4a911e912be20e84ae8263011c0e74017967a008400b81a7026112162978bea89032d042428b9b090115e601a89371679158e31985ef13a21a242d288410cd90cd62f2833507a1155e1218d5b04b90d1e495834681d71e54075451f91922f02277cb170b7d137e14087be89971edc53b419b8896066a158c0c10d8100de158803687b31eb41ec4367818a0d9a263cbcd1681061e0c38bb0877b13e41de448189022d02172c63305c90fbe1f78b388917112c59944338e3e18da208c82116890fe62458b4487b72d143288c090c850f564ee8b3c85e729d4179436f95aa21321a2c4050821052e0a58efc866f007400b80ae8567008c00f80ae85471c342b641a384ee217c109418f85660f0c519413390a22d0c2a5834481b7169c06440b59686152c198409d94da1c34238406793e2147a016c09d005a019a047c5e10c0102265958b4480b7064c5ed8088809b213c333400981b6013459e894106c2069c004852f054600240d1804d167a0d844a68b391232063c04782651672069c7d288c913c616dc5a1843900b6155412688d904ee02d42c1408f8266013459e894d03462ce448c818f06c2069c2d28a6d016e00242978fa5129e08fc1b983e102461b240728a830d620dbc13b8247121a) (ReplayFast.packedGroup 6 0xcf65c6833d122d272e6e689c5806a2bda2e0cdaf131503465a184eb051903362e080d1019a169c5cc499d917a36bc3c2457d903215f243bce8710ed05ee0bd8b40932312244528405141e2cda0e5c709039505a641e816892d710141f3468d8d1a2cda2cbce890b2d091e13b885f048d1f2643683a88e3b1f245a246c3912e1c7235fcf9114463e4a348cb45016e22ca2eecba109d21d622e2cb41039e1f8408f85c48a872e445ac44f3971a245c274c5fb1d350ede4b58ed486a302641a883b687630c1c27989b2854f09dc4318246837f2d142a181be80332d0c16e830708720ec42ee84191672152c361813b053a2cec3868a8300ae1d5413b84e9097e11ac153801917d113a65a184e908720c1c267830708361fd41f1401982ce00622eecb43132915b62ee821c83e329cc0f8450b8d7e2d945638a930cb5034e59c80c901a618cc3488640890f121c2858b4108ae15b223bc08108ed168e2d181fc93172e0457b880912ff00d44a5414b93de052c783497d87f61e824bdcd5b0cb525a66ad810692cb23341f5495387f6254a4adc41b05ea25da4a9c4050a1121866ad86d68d270d2c34943b1968613a41d841298d9e04a43a345418f72206a0d6c541035a2182236c84908d9252e6e18b58925b2cf46e280351b9a2eb214ec29d1685041e0838b65158e2a4c5c849219ab618845ce48e59ab61ed2222c44511c923ce36887b90e6a22f4479491f8da21ee439a881b11e506060c08b42922f3adc56d490b9d6e2b923acceb70eb1242675a8ae48cbb262c32e490193163a82465c9010cb921de4808ea0857b379415e48099bca2cfa2abc5571b751f962ab8dbc8533155c14c4243848636ea3dcc2431b791b461218298854b0a9436846d7854a1b5a3dac2a51b711afe4ce86be8e0b26743824107820e1afa213c34b084d024e04c80928e4b1c9459d46858d0a2d12226c43908990c5e062831685871ee41614677939a19da383c7071011160618385808f1306cc43b46398c722cea34bc7e5168906a656b8696826f06a409b4569869e15a231dc63b168117f606185fc8563031415846a5919a1a92320c6411671191e3238b448a63252429843678c121ed43c441c581820d9a0c3c1c5030d10ce46584328c5b1c24059862c8e9f2c5c3b6874e91cb1cd447248078eda201a479cb6904e923963e0827491ab2a0c2ae40bb91aa02ea02bc05716752386083870491af0c0c04145d9962e27c42ec40bb8b6602ea14ec139053922f659e8dc30c2a1d023b2c5571b5e0a646dd87348a2b14544f686b51685009e3b280268a2b2524210894715722acc1b081b30f4a2d0c29f85150a411cb6167872c8d4333f43508cfa8d4b2144261847081fb2cdc07e838d0e96077a33bc9250d4a19da066cb37081a0332396c58f0e59141e28383e48bef17dc35d48bb930a2b3c0e348838696063a096c119025a13ea0a8c35d02a103f659b85a501f921fe7c88f93144a26c437c4877836a069c3378b3c90cf293c17e830d061e13344338b17082e2d0a433c8e714860e8459b41fb810207ea430c5210a2b112c28a485b9622102619b8acf1699020e20480828f7b2d144a788b28a631ef429844278ef201dc213484d94e607b207cc07901f121162f283ea80772cdc040840904b200ea41cc44b106d0d36186834c906f06cc24c468595e610ac32546398c722f9434248098dca0d92114c80904522cf224cc34f093120865338266903327443a5481593f609bc4fe89529027239c35d4801810622d4260885a8ffb2bcc5d447f390ea120a3f2caeb151d1f4e59d8d6d0c4218aa3e0c78516d100e6532889700711efe4af849c8eab2d6c59d473f880a21aa365c6cb16810b465a182d109460ec235ec3fb07c91a1e27a8b428cbb1cfc3aa85fb1d3d196e4ce86bc808b249c4928187008a1fca0e9c1d3126e07061918b350381138e32d865f0cba138c343417791e624a42d081768c5735dc5b2419396722a1c31581d081172f6c04581928f4710ec0be477b88062e4a3bbc1a704b209323a6cb45162e02223a5c5a51455144e5a2853f0876144a3a0cdd11bcd1ce650d8a2116a11c9e53689fe8e373a4c2fc8b7680af2a0c02b47118fca259a37ccacf0ef51b8658b8bd28abf36bc01a855e8d1b1174346431f860e0c7a34ec7b70ca11a5e287808106f503d65a08ad701e9126629f849886170c2c5a2468d907e176a330cb17168919262d287408c87179c468462d8daa1d32314c6e11689087602d821c8be31c5c4fc437593a20dd202bc0571675176e2f683128b3729cc36a88848afb209c0ef45698a360542253c9e7130a2d2c057444d89ae15ba217c94f103110a64fe826f016e20621f7c50f0a360f6a1a0cf6713710cbe7e8862886570ae42ea431f88361a32154c34b0ffd0a4e38880a884fb1b7459b85a510822054214867b0bce11cc0e841f18b4a1d0a08ecb371082169414989d1143e0ddc44e87e50239060659e81390bb504de08f813682f729cc324417797f223ba0b5c8bb1685056e09d887281272cec5a1813909d626dc049815b1785055e34b869d03d905565a181dd06620b4c5a0849b15ae27c43a580f482a72ce44f183ee82a314fc18f413395062d0c59d82d9026503a609183de81cf031c45180e7036a1eb43d887af0f522cf4074827d166e054459d815501ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c233885106923df446f8d6f0bf23a4c0ac815d05023c4c7d28d5b04ba37bc4158b3919ce041c5c887b911e6226c45e875713aa2da428b833d0eba22242f286fb168a29b40b0815f08e201bc59e87a912e621441a48b4315e60eac1d383910c1e0cc4248848903ba04ec300808700ee000c35187870ff20db42d98675085210bc16c48899dd2223450a82ed0bd62df44fa8ef11dba235c23042f984b20be2437c16f10290be61ff86d5110a1f8c18d82fb05f11dd62f285c88df7005c3b046998ee61bea269cb151f3a1bf43ae89f513ee3dbc2828f8509a504ce42c869880df01bc099895e85b32d0c0af895f0eea000416c885103a212443638aa284f309e40ef483f9ab6142a41ecfa50df9146e4e981c6888f146c223483190b221bc5a848058a9a12422e9c13b0ba51f564648942822b045435147cb85be0b5a3dac5f912111e6e2fc8ba08ee3119c7b2414b9efa2d0c7ce8f9f1f223e4c4bc8f85096e052a39ac9f70e69168e4ab85a28ebf14ec37fc75d1632164c37f46f18ede1bc239bc75d16321b42346cd5b020d17ae3b9868c80573dbc28285eb005619f6256867c8e6b223437f470f863a0b32381ce930bf21d5a2d1c5a303bd038e73f80e28dff1dbc50a86f1895a2c541368f9d0c7d1b464fb8a150d831dbc58a868d895a3e7433ec2cd0c7f1bf418e42e39e0e0b8a316c6f11f35141628287708c3b14147c545fd93721dc22f5c9b91f15173e77b8f0c8a933bd43af44f38da21cda273c6d10e6912b67e886fe86a33f44381431d9fa212b214cc0870c7d0a4620283e8842b08542ab825d1aee196c5638db703322da45828b8d1dea3c2c50a89b91f12373457b8e871d3617fc76e8ef11e0e27bc7b78f851f3e16a45ab82990e6a1cf446585170eb627dc3b982910e1e0c747fe43178a9a2c8a049cb7901250a162a482848153139c054429d820e0a72161c4f31689012e386804a81cf299c07340c381860c5a062c0c50585072e0e58b3a835706ac1a842a58b720a9209bc43f026d02fe05f85fc867b0cf40d145b98a161ed22b6c25908ed135e21c84eb09ad14a628b875c88c339fc2dc4451965a3b72227c67d1111102e4f183d081c73a1c38d8edc80c72cf45768a94802f005c0318b4301c610e45a0844b168a113c22b863b114617241a58461164e0e3c30b877881c7038c59e8b3700c6005c5a1843916821b5441e8b3908962d1456c84eb08ae057c31d8a730d1a1694340889f0c5a219432484bb0f36077a071cb39166e018c00b8b4308961cbc5a2406380c6038c1fd80810e2e269412c829681c7018c4c08b3680c7005c0af806304e21f2c0718b370c662ce2071c01700c609c40af87cb002e2d040318b39168613ac26b8139016a26dc13889cd02be2cdc1a580e3061e23a439783d90ad9038e59b883f0962232422880fc810b1354294840b04bd018e00b808516860d2c2e78b390c662cdc07180628b9f2cf44e687ad1672217c4ff40e3869612f444340a98a8a1872042cb3d139a005c36080a90e6629b459c86dd0bd620f456e87ad162e1c5c4648b7b04de251c47e852301c61b1c15883650e8609643ed85a70faa173c04240a9802e2d0459b8b4309d6135c40285a513a229b441880a88d832d0435a8b4289af135c36049cd802e11045a04285850a12ba485c0df0d7e09e450048c79cfe3a4c2fc8b8e91372d7419b887981021c8a2dcce870e350dae2dc85b706d51f3e4ec83f7118e28ea3b5ca0f13ba273237bc985159e281a346cb370c66033c34646199dd218621dec4190779186637b843d1de913a6774875b0a7510f648484e912150eee06f86bf16a1005e00b8b45168614fc1fc429b9f223e4c06f89790f9a21e45128a230c320f1c2d6889b163a0eea122ce930bf20a6a0d1ce931152286a00bca350f5a2c5c5a181390a962ce4464883d0e2e1764536879f073a1dac3a78b4104e213f422b876d087a1f3c0d180170115068e122895f0132068a0b5cb4302ba257c3f0816a8327217c0c945998e2e25c42cc4135968610fc09a4a47825e124a2ccc9fd04de10842cc4a35967a2c5c59c883d0e2e1d3c3cf45eb929217aa515ce891d361f1a513c5f9053528865a182d30946124a21ec43d026508a66ed82291bb111861fd8081114a2882160c46508c20b02510c08117be18ea50dc5f9171927e65a287ad13f1283e6ad850a940f2b040574a019f223e4c06f887914460a2a2a1c2b3020910ee6ad89850a8505f621d817c93ff2c5c3e7476788360c1c28c41918b7204ec3b38190870727641c149f9962e18a2346c0d50d1906fe6e281bf167927766ad87b48ae321c42b849cd9b9a27120bec3550a3605f24d4c4c1057212a233bc1df135219da2b8c57103bd272e2ff890a9207273449288ee8ed71c5c5368b1714ad1b6e481891513b90cf6454833c894f26142c243779d0e0dda14ecb5d094e1ed20dfcb5d139506365ae8b8083172d0c2a5829c830326043b58b3910be16e413b8b41107e169459e81bf119229b438b8b3d162e2d0c27e81390a962a6c0c5818d0ae6091436d84570301260636a83868d5323ac12044f38a7e10ec3544377920213ca1a0c3411f1102a61bb80a9130127ae1a58b8a93d329e45318a5683e31b540f849dd9d523a4c5c746c3918e1b0a334c52f0cd1245e59e8dc5006a18320a5c14b1edd) (q (ReplayFast.packedGroup 6 0x206a17cc8eb08360faa125cf9d1ede3e1412542c19f0a09b47cf863e849717f41eb41059dd214ec082420f9efa2d0c5a08f6708ce1b0203ec07d078e0e02055c9e3089d01be037841b0b9101be536806f08ae083c00b88c90d2a02ac13883a8825b22a43cd40e78d1e124a055c20f168601bc22b86fb168a2cf412588c901562b740738939168225244a384390f4902ae6ad80171bde092c37d806f1686083c7be80ab1d2609746e18b3d0c2a13cc73f8aff0bf21d5c76a851711920b04774853b0eb6115c0258d6f0872119c7d282f9117a2da4463888d1e2604b41a5846512f904b650a8f6706d902ae037834b085e01bc22b86fb168a2cf43d4820f16821c7431d8143098229b44e384c707f6005c46486950f4a03cc07b82590156094459c8277025a190401283a6885f132444343a795120c9a17cc3fb0f7218ac19b82b30a5e1a4a160cb450f52115c3148af31682191c21c894f129a1e92125c0170921086e1c58a46841f083c1fd834b10d5083e00b8f7d04362d047b38b4300de119c21c8fa5041e092c37d8b4511be35bc16082710eed0b067498d5b04ba005c37d82c109ce37bc73f8aff0bf21d5c4648a6d1e262cf445e8a0d16d22c145d082f913aa339c0838b9108d50be67498e7f160a118417c424b802e1242107c0171ab62d0c037821b16820b0421c8fa508ce3d9c7be820f049609c43bb424b9ab61bec00b8ce7020e14ec1fd836107d23b54789825d1bde22f44798b690e06145c125836107220204452424b9dd2092a160c25d0f72041c673420f802e2afc5a1806f04362d0421c8fa508ce3d9c00b8f7d1ab6083c16082710eed0b0676a86fb1e26005c12e8def167a01dc774853b19ce041c3dc88f3117a2da4381851704971d6c4fb85eb162a28544468491118d083e37d8b4507f6086c5a08a9114da092c13b827116720d2c4648af904b202044be87d1052e13041e7820e8497005c3bb8017049608441d4424b9ab61bec0378b4304362d04536850f0872119c7b380171efa115c6f783fb1daa3e94789825d085e172429d82a9015e23246738a59020e2a0c3dc88f31ade22f45c88b6916ba1c0c4ea851703461d744fb85eb162a28544468b191dd23b741c8832b08c1086e00b86fb168a086c24880e684371bec037834b110e092c1a58b43087e119416088b70435092e03784570df62d1456c89db09820fec12c80ab1171086e5a280e707f60d2c3d04085810225d2037c08516821bec5a2801715b201bc06383fb0daa24cc260825901561aba0a7c5ab0ae502ae04081d706f101be0a78085168201bc37d8b4513e21c740da86470a9a005c56c8939167a09c45a1813900aa086c3d787b101ca02aa0a7c0850df62d145a08017029e1244073414f802e1bec5a2806f157e02145a08ad90daa24cc2608a6713e2053c33583fb04960d84552814307d20f942f28b39075209dc138864f104a077c00181f7009216ac35283a7067228ca125c01700de2afc1fd834b0172001c13b825904951a862d5898c876b0ed418e469f836a1ea410046759ede3e74250c41504af0d442d4831d0599026e4828852810b005c042809b00de095c37d8625167a2d143d48b4305ba2b741d4827b161e0284475842512621dec4a882ba893f0c241404085802e01bc0428271067504d67d285ea810b2d0c00b806f0df62d140428d6f11be095c275849e810b005c03786fb168a095c7898b4308ce3df433a85f91d2639fc6f78d5b04ba370c59e861509e62bfc3ab809b141a3ba446480e71ece29b429d83fb0696221c2e48ce7082610740838b910f7222f45b48b0517421d6c4fb846b13aa118474382f90c323e9450a84eb010a04d45878778893f028458783a90ef209ec0c284250ef60e7a235cb5d066e0acc12c8a9708ee0adc42989230df10d06424872681372d0c464834b07f601bc12c88b5010211dc452880107820d2c1fd80170522095c20e803110ea11ac04d408588ce127c2508875117e021404d8fa508de0d0233ac017092101c647381cf050201c22bbc0b713262f8a26fc2d3135d12461ff8425038622aa217c34b12e506460c888e286830d042f544299f3a3dbc1a88f85059a3e642d4831c8157108452e8851150602ac02d425784ae1c021d1cb3d170e2d0c1008139013205aa17cce8709d21864368424189820ae45a086d515b21e62082c75b0e6901de5058b4480df232400b8f1314da057c7d2815d02b205846ad86fb168a37bc238885100de005c0ac815d050201dc1208b0f11d501be5a08f650daa2b644f88b1f0d0222142bb83a316263df46698ed50a762e0c59c8ce711be01bc6b782f9074e10a434f86a10e720412214c5f91d26097428588f30eae145c3dc88bd16d2231c3ae89f71cfe370c59e88e513aa118476e8b19142a2c542f5877310fe12b45cf82cd172a0c7437686fd13ea0eae4aa8f9e874f2d0c09784b7073d0db62c986f085b30c74136407780ee29b400b816102be1bec5a284711686119c42883491efa237c6b785f91d263c4c7d2815d170e356c12e8def0a7601bc59e8ce7141a041c5c88ee90f7223cc45e875716d20b6400b8b4302b2057415c8b0f09bd0b6673f80e7160a3d9c5d0875b13ee17ac58a8a15111a242423089d516ba0cdc51782af152d01de00b8a6d02c2057c37d8b4508e201bc1fd853b1daa) (ReplayFast.packedGroup 6 0x339c59b8b39113206543828daf048611943c28def16d23a4c73f8b05088a1c0c2fc8ba1015636dc59d8b3d1b8637341ef880908c22cdc44c8e931cfe2c146b68b3b19a2356c310858f175e3b7c1da40ab81f62cdc1fc8f1319a21c146d7824308ca1e146f78b691d2639fc58284450e0617e45d088390a7636dc6b68b3b166e2d047b38467069a10e459c8ce70342226459e8dc5032a0f7c7be8035034e0a446e68817162211845d782a70f6a3b7c0558736889f2d047b384670ce90fe64518a73143d04365368a1e81f72d0c07d8b450a7e0fe207dc10d01f6140459d41cd839a14ca220c34b05ed10c644c82c884db3df43b98f851f3e0d44136842f94e20c7220fcaf10d59102e7b286d087bf18845ac43dd9ee218740dc42e593ea0b945be8f65088e17aa172cf6f0c3a06b40a5867c821b04345a281b308222d0a0cdca1505da113c3b8819a852306ac46c428794ce107a10aca670e1a296a086cb3b021a085454180fb13e20a8c46683f70849095e59c8b3b150614d421841b983722d0a10cce93144d08563f8810d9676043446f41ad9efa1dca0cdcf6f0c3a0862086cd6d19a2339c59b8b391132065410a80351e2604347b285f91daa1c146d7824308ca1e146f78b69118e39fc22287030a2e3a4c6db8b3b1ab61884396898b175e3a245968edd0dda173c50a819b1daa2cec0d08ee909d22d0c7be853b06961ba44fb81ad162a1dcc4fa82e91ede1bcc3168f9f04ad066e6e2858d177a3dbc30e853b0eba0ba44fb86f31f3e2d0c7be819b0ee618b412b421996863df441c87731f0a12b47cf842e842b370c59e8f13021a3d946688daf08ca37bc7498e7f0bf23b5407d8db71ada2cec59b8d5b0c42196c4c584611dba2ce467381a105aa22647748baf1efa14ec77886e913ea0ba47b786f30c5a2324386840b042906e67be8698821b2cec08688de836f161436b41778d120c4a086c10d10722d0a086c8c9036e2cdc2d280fb14e6240c7898ed51b5e33442328db71bde35b46ad865b167618844c584611dba111c2fc870504861e145b488c71cfe111438185171d260a1c5418b13161a303c3868ac3052200d40d38b3919ce16dc44c80910e5a05dc5d7884d0dda173c10c8dc50b1a2ef417286c303720f742b08a05021a09dc22043dd95060024471898f081e0f74565865685cb3df450a8b7d1f3a3ba4274858b05da3dc43b784a08433035459d8b390b6e1cec43482190c7a17941a585610f9e0fa2148c5a5167629cc3868ac3161a2c4c5418903167a18e442682e506962ce405d8603085610c41488a3a85cb2cec3868a8316722cf459d85b710d2024430187eb01de2d4440583d4836f2cec0db80fa850f2cdc59d8daf01f637bc76a870504861194222878516d21c0c28b88c71ada356c32d8db70c42262c2308edd1e263df414382e516850a1e3108447167a370c1ef828717ce102a223c46716850f7e2d28a730c422cf46e18287045224dc0e981ed064616bc19085d1141219641ef444193ae0932172c03508ce2cec78986211bde36bc14384411b8905de2d281770afe1e0449482e4850f2d64143444188ce3c4c59d853b0eba2c6422789f51de23ba40d0440b8b4a29cc561893703a607b419185af0afe1e04172c6590ba10a1e76a8b11175e1bb42e7853b0eba27d422741b7950627c424740fb81f62d140db8b41069e06d4297868681f72cec07d8b37086606dc3e18bf50a3d03ee07d88df167503ee3f88b3b11be0a1c6d784651b6e35b46ad865b1bde2cec310898b1daa1c1412184450f0a2da43818517166e03ec5a142879b5e11946db8d6d1ab6196c6f78b3b0c42262c59b8ed50e0a090c222878516d21c0c28b8b3d167606842828b42837323245418b390b6e278c205884b115e04920dbc2e508822d145a08287037206dc4f94287968a0ae414383f706aa0bfc07c8446888311041728b4316820ae41fb80f916761c3454189eb119a0bfc17d847114de171207cc35701f111063f882e5968212442208b43166e0b9459d847f10c62ce2249cf130da111fe2198a83162e13bc31a853285cb3b546b68d5b0cb636bc2328db7167618845c082e5006a37bc57b84910e0a090c3c28bad0bf23a4c73f84e70e7a1d5c28b8b3701f73b542308edd1bde2d0473f8e93160a231c59d86211b5e03ec73f8b3b03420ed207dc917175e11fc07d827707520d340d588d881f73b5437685cf168210e47b380ab033603ea23fced51dba0ed207dc53b0eba124a055cb410a5e02ac0b38165121a12fc37580fb060612c207dca6d16761c3446485a50e96116c260847f0246099c0598a05104502ae59d870d11922a0c2aa88db167228142db80ab13c603ea172c4df162e2cdc59d82e51671137e2488e7f1d261c146d7824308ca1e146f78b691daa17e4273873d0eae145c6db8d6d1676356c310865b1316144c26f8b368a272d0c282ce7f1d262c142308ed51dba0ed674386191dd23bc429d82eb1ece13a42c98b4108ce17f441c8f7d162a3e741a88f13076a0b32015c75d13ea27dc01544df967a2cec0d044938b260bac107424b9d0e3ba427486190a7620e477889f7142a092a248cb411686144c46f8b3a88d714ec39b44658e0a1f4a227ca1505da14145be84ad1f3a10be31f82cc87af137c0ee43a7968a2bcc570424b962a27d4125436d8fca))) (q (q (ReplayFast.packedGroup 6 0xfdc1a5832b07220fb20e6c04d05462d0458b8b4301420ab40e688e7050222e42e38bab04aa096c209841d10ea120c1948315084908c659b8713042216ac2b085310bd2182c2b38b3d080206d459841cd96820bfc0ae842507520fcc1fe8329065a09ec13487f2827f0cac1c88512823b29b44648a5d0f4a04362a98895178d01fe66884a6809b2d045a18b6f009a2ce403f8a6d023903b63fe8b3c80ff3b5459b8b39009a22645a08b4308ce39fc1518f6719a21c146d784330486356c2858db70f0a1cf4464872f162e1c5c1c38a6d167a371449684fd1e26048c7be8035034e232c153851701da2cdc0268b390e5e2d0459e81a7054609c45a1843900fe0432076cfa50f3e0e7422b8d6f19ce05f41528e8706ee03b4197410d81260802076c71b165a0b44057855e80ff2c5c43181cd009501365a082a316862ce403f80ed166e274435a804d166e169453688c9143e0ccc429404d9192162c086857d017629b444a896112da1284534804d108e04fc59e840f04e2069c53f887b04a103b62e285551daa33443828daf086639fc6f78aff0486356c285878516d2232c28b8b4116862ce459b807f054622642338f670872057c673822f07523a1c13889011b861b5c7be824b02be0ea413d834b1bde1c6c596830707622c4407684e109aa0fc4118424b9dba3c4c12545c596822d0c2aa86b51daa1c146d784331cfe37bc57f82431ab6142c3c28b691196145c6db807f08ce0a8c7b38fa5073a35bc32d8f7d1e2604141bb88c70846062c4e04555966e2ce403f8cd116822d0c15188991ece17141518555167a069c07245c59f4a23245368f7d1e263b543828daf086639fc6f78aff0486356c285878516d2232c28b80a108ce1ad42d785cf118e1d7c76e8461045e339a2d7c34b0a5e01e430b839509bd155659c8b37034235bc5a18def19a2356c44c8ce7045e2d044648a6d0d6a16ba26fc4df06f901fe59b807f16722d045a182a30b4a23245898b0d021a02ec5368375094215f4423840f12c204fe35a83b5167a09c40d3813e876b10ac34b433382be2cdc35a85a513a225bc4b6896108021554132884f108e2cf43578525036a224203fc5c51dd23b5466887051b5e10cc73f8def15fe090c59b8b391132339c346878516d2232c28b8b431ab608bc743837700fe3b543828daf086639fc6f78aff04861a343c28b691196145c74389010ece118476e83b480ff14ec4468b410d6a3b542338daf1f4a237c4648a6d1ade3c4c03f8a1500563bc476e871b165a106c3968519066e0acc19983d68b9f106c47585188b8b3b5466887051b5e10cc73f8def15fe090c59b8b391132339c346878516d2232c28b8b411686119c7b38d5b045e3a1c1bb8f130b8a3e942e885c511be35bc7d282a316862ce476a8cd10e0a36bc2198e7f1bde2bfc1218b371132339c346878516d2232c28b822f06ee3c4c7438d5b1682119c7b38f7d0b9e11ac76e871b165a162419b8acf169a2c4436b818b1b85174659e8dc5006a05f436b8b11135a3b747be846a80573d9c0158b408b9f1ad45a045c58546057c2e28b3716862ce46688def1132339c11788c914da356c0d08d6f107216ba2e2cb3d04e20ea22d7cf7d0546057c7898ed51bde33443828daf04862cdc59c889919ce1a343c28b691cfe0ddc2198aff1196145c5a08b4308ce17e47b3853b00fe1d9c3ae8e9308c20ea44fb8edd04e21dbc58c8dc3142a1b5c58a844f13ea1bb436f82d506d22c42253c22f13ce36bc6ad850b1b6e262c25380d50ded11fe3db885d08fd06de6ad8cd1166e10ec0db44a79b5e33446ad850b1b6e2cdc11784a71315163e39f890511dd162e4648b3704ca128444a810c8b0b18cc2c2423b8d1608ea2b5c68b0ad5161642f863c847716b411d457f8b122eba152cd5b19a22cdc44c82a515ee205c6f786d70e5e37122bec5a510a9157618385188a6b26241d440f181e21f22299c0790c2e13041ca837c844b152c0d38271027208945b1451387ee2d52117cdaf1ab6142c6db82a5045e108a078c25b01e1108e57b83d31b5e262c57b83698af21bda1b1c36306d2108a288c34b0a5e2f5c15481dc81fb2cdc42086330cf603f2282c1ab0f7d0dd6467837489432cdc4e885a5080217a42f785ab094113be09189d680ff12fc03f83c70696137e2608990894329b425044bf8a5e01fc1e3834b06f9128646d857c84e737646ed8611137a203c13944338486139a151c0ab05461d9a218c3f701f1105e260808712de0df2185c70d108e1dfc39342c399a22cdc59c8ce708610a8e5a082a3168a14741ae82c316850a8e46f8b3a84af1ed421940fb86461442055c30b166e03ec05584a107f2095c20b8b4284af2d141ae8b3b15061f7c15188d304ae171a185c0ab168a2cf42508b3b03662a0c18584570e1a157420b8b42894302ac5a08b6f16850af65d6897f057912465158edc88673ba430c85490da1088e76e86fe815702ac58b8b3701f62cec42084330446147a0e6cb1713f629244b8870b0399123e50a8ee916163dc430e84e905da06e2054c41d015112160b383a888cb0c8c2f081de87bf3dbc30e81ad095a0b34445831c869b10ac33740ab8156237c59d42a7844a1212055cb430fe203ec59b83f9166e03ec4e88b41069a2ce405582910aaa16942008a6d12de287a055cd6d19a2) (ReplayFast.packedGroup 6 0x7062728b0882fb29b459b8849104e07020a6c40701320dc41df406380c605341648b4102fa2d0a0f8cb410d0229cc25d4063967a018c0f88aaf1566053459b8b390e52081c2b48b42840f2d0431d889705a105de2f6817681c32f2c59c8247068a03840f641f188222d0a0e0cb370b4a21243a582b883732cdc50884170a11018e5a18b37029a018c2368b41073a14fc4a24063829a018c59d801682172c445d7829e80c7018c5a140678b2a0742031c06308961262031cb4305d6018c46480670d6a2d02031c2eb1676018c0728b3b021608c45a1410f966e248c191845d0bb5042e4648b3b16822aec58f40cb838a269a031cb431072232459d82eb029a2cdc0318b430d6a033c0658b4115b2299436989f10fae1a545b6812b04ca1922031c0630d6a2d0a031cfa511920bac59b8b4113e22c7c3778811167202ec5a08a6511920bac59c8a7f1eca053459e87a9166e018c5a089f114ca2744451810b0a2a14c436588fb0971018e0dc8af302de1b0c30781d1021e16f43c3806310b2265c0e041b9966e053473f8def19a21c146b7883f03e2339c59c889911ca275474384611d261ee445e8b69160a186476a8edd040e17e42738aff0eae2e842748593087a370c59e8f131efa2c547748ed51dba3bc429d820d09a606e443f82e90dd22ebc6ad82d485d710445a142079dd214ec10342e38c66039201ccb370072166a168c5ab0b3507c6168814d166e21241a781f116721cfc01c42d1968215a45a142c9966e21243a481f0810f021c26f42b983be17b42004039966e169428480390bce16aa153c4471ec90a8e4de893513850a7e3768606850b14ec58c42578a761d720c9c193167105365a1814d0a420d3c27a422787a60da20a6c24d029a17645a1844b093106ae6ad8daf0dae339a0a6c14d053e089c0a6829f168611540d58256844f02ac5a18453044d095e47584fe82a310ac05b808e804b3e447c986bf01be25e451288310049053673f8cd10e0a36bc21982431ab6142c3c2873d1bde2da44658b37049a054459c8285167a0a8c76a85171b6e370c6e68fa511323d9429d82570a7639fc66887051b5e10cc1218d5b0a161e1439e8def16d2232c59b824d02a22ce41428b3d05463b5428b8dc313e23e941aa889914e6169420d8ce7045e0ddc1528edd1632053459b824d02a22ce459e82a306aa14845a1849908aa1cfc27f88c9103a14cc475414d9dd22d0c24c853f05ba016416d845507660f0c04f80af0e7e232401c814d04723c4c27f820d11d6123c0f182c90b561e946b78d6d14b22ad455388690ed217d212bc8c711be35bc32d842308c23b7458c8ce704e62ebc3768b43054e33443828daf0486356c28587851bde2da44638db71b9a237c6b7865b0846118476e8b1905d639fc219873d1196145c3ae8593166e17e47498fa51132093478989f51ede18740d6814b0372161c1748f7d1f0a3e647c88f9310fe12d45128256854f3ba437482e31e26123a152ce7f045e3a1c59688df1ade09ca151c3a113da14c4468428590722d0a139cdaf1ab6370c36b8b3d10b616220a8c51d02a22d0a12bc2390b1909360158b45036600ac5a28b410a3a0d74343424b967a00d46e28daf19a2339c36b8b610f8d08c628e83630f45089e09c854b04e2069c3df824d0447101c04c81d9043d04c6050895f116e04c2078cb41057214bc2ea83c5078212fc15680f90142257c45b81cf008e10642eb812108fa136c078422189e20a120e6cb15085106de1388484823f047c0d78672823b1e944a7868481f30ae4218406b968210e44d0402b966e16940158b39009a0a8c5a088c914da03e41c6872f0e2e2cf45a1827109fa04e42a581a70e620804510806b044212bc1138003023a2d0c5a0852f05720fdc195893d07820e4c0ec8a81140503e659c8b37005601341518b41036e03e417e815f089a2d0a07ccb43055a03e40f1853112be2cf413883a8836f33443828daf0486356c28587851bde2da4222802b166e2ce444c804d1ece2d0476a852f07ee0d2c29d86670ffe02bc3f88fa511be3c4c51f8b431efa35bc749870319ce119c35a80370e5a0cf45158517044504764e8856308c903e64e885a5102a0472075ce891456095a015cb371672226402682a3168233446ad81cd162e2c4c5868def1e2603ac77482311f4a237c6b7802b16863df423386b519ce03e4108853516722cdc2988cd10e0a36bc1218d5b0a161e146f78b69088a2264117865d13a229b446485a50bf20a8c7b382110b560ea42a9889504e222b447b8dc3036e23fc1398e93162222a47448a2b1742095a07ccb3716820a8c02681cd16862ee45368b410a5e0ae41fb834b084a2eac0e1847d09de22e2015c65b0e0a36bc121850b0f0a2da42228f131b6e2d0476a852f05720fdc51f853b0cce03e41548e930e0602bc67385170b821cb40d18a2b111a3b7450a8ef104962d0c233802a849711244f9423188722d0a075cb1714da2c345898b371192115c2d28b4104962744592823117b21ac452c857510a22d0c5dc82a5054e0ca419680ea854f109418a831901d50a965a18b3d0a9609c40d383a30751092e12582b907ee0bfc07c87e1168503ae592894113a2278c53680bb11921694298842b0cde0ed40e8850f056211f409183730e8e211c0758b51081e1c54232424b8a5e)) (q (ReplayFast.packedGroup 6 0x339c59b8d5b19a22c1c03f8e7f0e0a36bc121850b0f0a2da476a8377111a3a1c480843315fe232c2ee84e9142a0bb459c8899049a3df40658f7d1f4a3ba45a284470316024c152820c81973d9401bca1505da3ba43688b1510fe1dcc2c484ad165a00dc166409d845225e4588845108d5025650a82ed01272df42f54037863a1bf410683aa805f106c1624019805e00dc0318b4513fa27ec00c8b39166e21241658a6d0b4a2324541856102ee043c04a820880bb2cf43d488c91506303c1b78919083e21a4137805d0e5218243718aa90d3608143d3891b13be1fdc53084a9029221c42d0878b047500660318b45005e04ac049801911bd024e0318b45006e00bc59b88490b4a1c34536874516722cf420d8b37123221a402e826f0ea2179c1a5895312ca0fac183809c80bb2cf43d4891904de1ca43048aa90be900be01b8063168a2cdc017886f167100be59c803700c62d144f88f6700ba303c22b8f1302562cdc44c80cb1ab60d0c6f78e7f19a21c1459d883f0f72139c57f8e930bf21d5c76a851700c6339c2dc819916d2231c0498fa5005e093a065cb3700c62d1401b89fd13f615844f88f6700ba23246078def1cfe1c1441f87b909ce2bfc74985f90eae3c4c09588bd16d22c145d080cb1092169453683430bce05dc1898ed50d16231c0498fa5149628f446d81df021e025606c87a680bb2ce40318b45006e2cdc02e816f13f6032a02ecb3b00c62d1401b89f108ae18941644037812a01740318b45166e00dc59c8105919205bc17388b1019500de59c805d166e018c04a80f30bf23a4c6f78e7f19a21c1449087b909ce2bfc3ab853b0c42356c0828ee904da3d9c789812b11320d0c76a851719ce1d6c2dc89f703322da4463888d142a2cdc44c8d5b1ece3c4c6f7806319a23df458a82d1041a118401b80e51ad903ce5a2804b16262cdc2d288c914da240c185870d06821e0c2e5836f167a1ea407787f70cae0f540798b39167a21241658a83119216dc0658869040a051c48e410580ba018c46f8b44812b0174095809500c62d1400c8a831192027204ac05d00c60d2c5a28b3d0e0e2cdc424841b0e1a0b2c0828307063e0fb459c809512a5041646f8b44812b190c0be405d967229b459b8849038a37bc73f8705167620fc3dc84e715fe04142fc8e930eae232404a827100ba09b47b38f1300c62d140b789e301760d0c06580b71daa01dc45886830a2e0db44478b69118e095c4fb81591b8a2cdc44c8cd11bde1dac673415988c23b741428a151686083c7d2815f0b620b8c1b5817707a229142d14105812a04ac0c58b3a812b01740318b45167a1ea41d38b3900ef2cdc0e288c9168a2bcc0b7860f13c602ec06580b7116201dc1a5899b0f66143c1e483830371024e5a18f7d08ce041202ecb3b05d6039459c815904da3c4c6f78ce71ece0d0c29d8ee91cfe3344382883f0f72139c57f85f91d261d5c76a85170eb627dc59b88991f4a018c472819916d2231c4468a15041d00be59d822102be09c45a18093153613ac09c854b0b6200bc1a4828d10e6087c04a81a500ba23120acc2eb1676062c095414d967609c409c84f9029a265421f815917b60ef2175cee91bde39fc6688705107e1ee42738aff04da3d9c789812b00c62cdc45e8b6911960b2474985f9160a2e8459c8ce711320d0c4728ed513aa14ec1bb846109d2223410689f7142a3dbc30e82d196863df4233876f089d0b2603182c91f4a1d9a164cd5b1bde39fc6688705107e1ee42738aff117a2da44658ee91ece3c4c59b8b3919ce22641a185b91daa275429d851706ee1d6c44689f7142a083a136cb3708da09b20a6c34b08360b742e7814d10d509b659b8b3b05d6127459b8063168a09b459e87a915b22bcc32b894f129a0b42136cb3708da2cdc59d82eb093a3ba459b82c913a214ec76a8def1cfe334438289d916722264673868d0f72139c57f8d6f11ca06645b488cb0a2e1d6c0318f1302562cf46e189d51d0e0ddc4468a1505da356c2cd82ff135a08341948fa5063e29441364329966e27441a5853b1daa27647748f1307ba0ba4374886b175d0c664648a65130a2b3c0f6426d975e1ba41748f7d1ee22df413642ff973e0cdc1598510859300e459c42b983c6173a0f8ca8311922994191882d068a246a095cb37168211b45a08063168a27c459b812b16722b6459d827105d6094413282c90b4a1b340f8412b82562cdc2368b408257018c5a28b4113e204ac59e8063168a1ea45798b4115b2195c4a78207166d07362b58b3882572d040318b4513e23c4c7b28ee9025617e46f78e7f167a185466887051b8613cc57f883f0f7222f45b488cb1d262c145d08b3700c614ec3ad89f71672339c44c88e513aa3a1c2308619142a07340318b4505922ce20e6cee91eca2d045a2897911823df43b7820d03990a6e31e829a8257018c5a28b4113e20ae41a5841b02560c1c1f1412b80c62d145a089f102560b2459c42eb82c2166a16acdef1ab600da095cee91bde39fc11487051b8613cc57f8063168a2d0456c86d30d0204ac6c28f7d12f23d947d288c11daa14ec7898def0e0a35bc41f87b9117a2da446585170eb61b44446837713aa25ec5ae42c996822b6459b8207109219c42f3862f16fd05de0bb8b3685732cdc0318b45167a2d0456c8077129e081a118c2710e61) (ReplayFast.packedGroup 6 0x69c0d98def00123ba41268cd1166e09cc1fc8baf1daa083429d86e916fa0ba404e406388361462026c019083606bc0d888eb0a31002659b8019049a00240d981a7167a2ce431981530b66024a01bcb45006e192a004c0090032069c59e8b37034100265a180871676028c00c81a7166e2cf402681b3168a303c5898b0d049a1b0c57981b51f4a00240af8a51148213ac3c48acb167218c459e860f119229942d2890300c6023c0e8839702120f844108847047a103c0c840879cfe37bc66887051b5e090c6b7883f0f0a2da40518e93160a00640d38dc31b6e373459b8b391132339c430880908c21ed402681b3168a2c4c586843315fe232c2fc8ba1167a356c1398baf1efa3b7c04340a3803206bc0d885ce811f2ce44f185a50c5e023c0e6884c80c71b3c09481151041013666887051b5e10cc73f8def15fe090c41f878516d2232c00c81b5034e2cf40d98b45049a181476a8517009a231c12b88c915e627c4325894f001225341ed8ad114ca3c4c6e18db71b9a2cdc59c8ce71132218440484611dba0a142d286a112063df453c8a7f1386042c051404d8ece00640da81a7167a06cc5a2824d15e627c4325894f129a29942d585728033029c00c804d00c62d1400b88df1675029e0268063168a09344f88019162e1e7a051ca15012a0bb42238f650145019630b8778809b018c5a2801900ca013459b8b39002e0f6459d40a39ede18740d684ad1efa0b02049cb390c1e217c2c289e3168a1b0c58b8a650f7a1a442658495018a028c41640658032019403185011689019600c8063168a2cdc59c80650e5e2cf2032cb43166e2ce400c83f900c62cec275815f04422d14580825b0e5e024a01bcc0d0c89006600c8065167a00dc053834b060e106c1f140a781ca02aa04ec7731ee23e147cf8351085e0b32049cb3d1686219459d813904e20d2c2a58731044a08740cb81db03b2029c1be4037806e00640328def1ab62cdc12683f91daa018c5a288df1f4a3df45a18b3d006a36bc668850b1b6e37146e68af70e0a090c3c28b691cfe3a1c480843315fe232c2ee837704ae35bc789824d166e14ec59c8ce711321b5c1258b111dba0a1450a82ed05ca1bb45d782c3029a21fc2054037803201946ad8063168a237c6b78fa51e2637bc59b824d07f23ba459e80351b5e33442858db71b8a373457b8e7f0e0a090c3c28b691daa0ddc29d888d1d0e24042198aff1196177412b824d166e2ce467388990496083401b4065966e024c0d08b3b0032093404e8063168a2bcc5398b4300ca3d9406586c90e26275c3574065803237bc59b8d5b19a22c1c673807f1cfe1c146d782430a161e145b4824d07f23b541bb80e108c23b741428e87120210cc57f88cb0bba095c7898a1505da3df45a1853b00c62d1404986c3167202ec2d28a731192240c4f881a11ade2cec2fc809d11322c543b9810f00120d343428ad115962c4c03280df136e036206fce931ab636bc73f8dc304e62ebc376829f02963dbc1a88f85059a0c742d48f990c5a037c17489c30b19043e142853b04ae1cdc0cd887f0afe0a7a070c767013903660af81b70541027600c8def166e356c6688b0719ce01fc3828daf0486142c3c28b691cfe3a1c480843315fe232c2ee8b39012609340318b451f4a27c40878ed506ee036400c8def166e356c6688b0719ce01fc73f87051b5e090c285878516d2018c1268093021e3b541bb8e87120210cc57f88cb0bba027206cc46111be232436180bb1dba35bc08e8b13161a3df4043cb37049a0a1412b8f13142a0bb42d28a731192240c0878ed50c1e2264668834b0a760b943768baf0b12360c6c2833705661e5c43f831900ca1e7419c846b0d1211644058f650cf214bc043409d9efa2d0c5a28b3711be35bc59d810f1f4a3c4c5398d5b069604ac0708f6516722cdc05d8b450d86278c464810f1daa226467385a519a2158406c81cd06322134167809c82572ce405d88c914e6169406087130b1e2282087ca730b4a2d144e8894115ae228c1ba85bb0699038605085cf057223442d740d982a20742065c8c902be0fe41a580a101ca1abc13280cb14761f3c25883e90ef2160c03c838f0911032e59c82470176232453985a50ac224fc0e8863d079e1824070882c8127024c73f80191bde339c59b8d5b19a22c1c03f8e870e0a36bc121850b0f0a2da448080cb08c218642198aff119617742748f13142a0bb412683f90a760d2c76a8ee9041a02ac59c889900c63df45be877301b23d942238f9d01ca0d446e182cd0dae0c742d484151ee20ba43748baf04e62c446b782290af207c206cc019049a018c5a28b3701960fe40498ee91e2637bc6738d5b19a22c1c03f8461041a39fc74387051b5e090c285878516d2240430c8b4308662bfc46585dd09d23df44f88a1505da2df43b9853b06963b540558b3911323dbc7c28f9f06a20b3418e85a91f3218b47c88f9310fe0ba451289b10dd208e45d78b110b1206ac6b78dc3009621a41718b13161a0a6a049c0191bde339c59b8d5b19a22c1c03f80cb08c209341fc8ee91e26083473f8e870e0a36bc121850b0f0a2da4480861908662bfc46585dd09d22ce444c8063168a3e9446f8d6f006f28541768f7d0126111c7b28036819737bc00c80630836157459b824d07f23c4c5a288df167635bc7d28ee90a76)))) (q (q (ReplayFast.packedGroup 6 0x23c59e8ad712821e24072408f8ae6015410880dd0bd209441328ae28117256c004406785ce22c4033407f80160d0c59c406782de019a02aca67029d007e1b082f68017002c5a2801f150609344f880090fe2085200fc34b00120fdc0008b431676007c59c800b049a00043078b4515e627c41a589e300120fdc59b80bb14ce1fc42b98713016e1a1445887b313360f24519401f967a069c138823104020e5404c82ab12be09440ed81d906fd002e5a28b39166e00040b780090016007c4ad8054803f01fc5a0400b9672007c00587f1001101fe59b800910de1c34180852f027d01565418b450c5227c43d784210aee0b9c4cc864680172cf45a18b3b027209c42a58b45166e00040b7800910de02ec03f82ad00160fbc0da87af0d3e1cc402a8421013229744af885117b62884392407f967a2cec09c854b168a2d043148a67036a1ebc34f8573098e015405b8421075e0844323868f17b60c5a005cb3d167609c41958391072a10dc0058512803f2cdc00081a116762d143d48b43001218a4078400180022d1400f88de80172cf4138800b020622da00fc7f10011006e00f801b168604bc06840778b6e218c59b8633001201dc220800880ef0f643908a8307ee093403b8a530fde23341a5884480ef2cf405581a7066901666e28dcd167a06fc57b8059066e1e34115405999ce01fa00bc2251b8500065a28b3b0002005c12685d90fe20022000cb3b168600240008f6501420fdc1a586b9084a22dc30b8079071e19a2000c00100b22cec357825b04aa37bc66887051ade20fc3dc8daf0f0a2da46738b3716722264117808f1d2622a4222865d00ee022c7d28f131efa2d0c00483f70d721094209841d05f612cc075850504e5024e357854b027209c411187be811f002451f408b80121fc2043c4ab03e5016e59d8b3d046204e4138822500b501de749812c80b300240e1842507ed000659c834316762d0c00480f10001006613d80a8800301645a28b3b166e2ce40008019168a303c02c800916722cdc5a285310f522b6442486d5018e02ec14486570ff21f743ec87db067e10840e887ed0ae211742d686270bca1ae2000cb3d04e22d0c09c854b0be62b6442486d50176069c11882130622026455080010f7d01667898def19a21c1441f87b909ce3ba47be8009166e3b5429d8a3f1d262ce4673889911ca06645b482750e06145c3ad80591f4a01dc0d38087168a1ea456c80591f4a01dc0d3853b1dd23b540048a3f1bde33443828b3b1ade20fc3dc84e707ee339c59b8b39113223940cc8b6904ea1c0c28b875b06963df45a1884904821b5451983c3078e02bc16a81a3009a1fec3e684931eca0ab407c87be810f37143b581a3009a01741068a2b1686152c59d8271027201546e28b450012090459b83f716722264673834b1bde35bc6688a33078602bc6ad859080ef2d1402c8fa50a763ba476a8009147e37bc66887051ade20fc3dc84e707ee339c59b8b39113223940cc8b6904ea1c0c28b875b1d260d2c7898f7d167a370c4ea86150346013402e820d14562c441208a3307860f1c0578d5b0db101663f88008809f2cec5a1854b02720894045403985ea106c02c804e80332d1459b8019168606d459d87a916722cf413881390a96015411887b1119229b440a868f0d2a016c51082068033006459d8b4300122ce41a180f080332d144f8871d06c22d0c56c8ae914ca2cec464868f00120fdc12086d5018e28cc00c8b371092169400482070f22179c07b866280332d0c15683c707ee028407c88b7026225dc28884190435002603b80090072005c59d8b4511be2cdc1a5808702d200640dd81bd0ef204442588a6d052609f459c4087801200e400b8b37168a2cec23f8b3c80ef06cc00c4039803206cc01c406393be246a02eca1505da017201cc00900720d0c59c405d87be0a9c04a40398072069c00c40398072002459c8077167900e600c81a700722ce45a2806300122cdc02e80f28073356c6688d6f0cb614ec77480631daa37bc382850b0f7226745b488c7111a17e47498e7f1b86002459e861509e62bfc3ab85170eb62d1459b8b3919ce0a7478989d5142a1184176820d00722d047b38f6f0c3a0b4201cc8c914da002459b88490b4a00640da80390daa27c456c89d903ae07541bc84c10642285c47884bb124615c2031c019035e06c42e7404d9dd214ec4464009809a09340048019036617645a2404d80322cdc00481b1035e1de459c842513b2232407e4009968600640d98b45009a237c1268b3707f23df400c81a71b8636bc126804d00c602ac6738b3716721a346db8dcd035e06c43bc88c914ca2cf46f78f1306960024275815f087226cc1d4846f030a0e7a004cf650012118457b82290af2074c19181c080131c146d78243166e1a343c28b691daa231c0048ee90a7622342fc84331cfe2bfc7498757160a2e843ae8a1505da2c543b988c9049a00640d98b4513e229940d38b3d041a3dbc7c28f9f0b4a012c1a88903161a2c4c166831d0b523e647c88f930d7e25e448583bb144a11a442381330476200c0ef4063803206bc0d888eb00c5013673f8def19a21c146d782431ade20fc3c28b69009a3a4c58280090032069c6e18db71b9a2cdc59c889919ce21844048e8708c218642fc843315fe232c5d084e91e2628541768f7d0032) (q (ReplayFast.packedGroup 6 0xaf2082c30d137d03ae02381dc80b7261c4e5805b13ee03ac047410391fa1e3a023c30f02c6011a07cc8c914da03e207ec4f309ce18546d78242810b021428840fb93be046a069c259001a204c03a809f01a503e6292885281ef00045558aa703662d0c35a8b4101ee2cec455879f168620e207bca830e1a178a078c33d0bf62e32075ca1500990276421809c81b3210c5c680d8815721ac24f84248117210c045406f815601bc59d877d01d601bc59d870d04c211da055c0ab08361722075ca6d057d02ae0558b4300de2cec541870d091620da055c06f16762d1446f806f015603ac07884c3099223345a287a916761c3459c886900ae04ec3ba8a8305ae246c16f8805040903c61fd842481d701bc59d80eb061a0c3c47480f081e704dc5da40f18986132446685c9084e2ce42f287cb0de902ae0558b3d168a01bc59d8b3904b2151c58b8807009503ae1fd842480d73df45a18b411ece119c03540ab968601bc59d8a830e1a03ac05580f106ba14fc46481b3090d03c60378b3b01d6237a055c0eb00de2cec46f8b4480d72c5409a4043863a010c055806a81d713340b281670fc5039659c85b70eea08b448d40e1919a109206fc28b04f10376421837701b327dc4468a15011f2d0c7be8467011d00965c6802481672cec05981df02320a0a04acb7301a100960128b53050a0252068cee90a762d22065caf7020e215a063cce71ab62e4421d8ce716722d642a1886081333a4c4548098818b01342c940ab854e2552054caf70812029e0c680a3938a252c40440359b8a2cf401a84f2813b223404a40998bf200aa045c9f7011502564fb8a15011f2c542fe808e81273a4c248408f80ba010c16c408b911a1dbc50a805d162a010c387407f950614f203cc5f916a5009629d802480ef04c40ee407386be06c4039406b9f3e20f2021cf9d107900fe021803e8083010401f40679d12240202ecfa50959016e3ac854880b3145c2a4402b97421d6a012c7590eb9007e2ff8ede8013002432984e28003000400f8b43001206cc24c845507ee14841ae85070d7222dc30b8079071e0c541c2401f80022d0c0d9841080170b843814005888a1c0a000cb4500162c5c0128001049a002c2ec8b4480032d140058001003e01645a1807716710006012805901562cdc000800b049a2ce40158b3d1686278c275815f04e221941b5800510822ce4319871714ce016c09286cf0f26099a02dc59f03f9001659e81a7000a016a02cca2d0011007e012824d00160004004801f116500ae5a288b30f7a25343884025966e002c59c8b4507b2002c5a2802516822cec58b8b37167200040b787ad0be2060401589410b322872015cb4300122cec04c8000804b00044fc800b967200945a2806b00562b7459b85f3109200040b78b411282028c0d3808b13c6002c5a18c0f017601745a180590011017659d870d0b6e019c4698421136a2a841b286c70a9a0172033cb39167616dc541870d1092278c1738067123622bc3d783650d8e0ee4188854f027619b2035c025168a2b5c05181a70002022c59c89e300162cdc60780bb0a1a01ac03f80a316860164004407f966e00940008095168901ae59d80ab0e1a16dc0b788490daa17cc4da8aa10a9a2a3402ec3110276085c336843480b3069c1568092804b3b54668870519ce2cdc59c88990d1a1ee45a18009004a356c2dc819909ce37bc5b482e101161c0c28b8b07168a00ac4248b4108ce3d9c0518e93001600047be8f1300b2002401280f11685016659d8d6d0342188402c8dc5034616445158edd08d63e9451c806b0b4a03a2012cb371672022c5a28001011e00240008b4301323b546f78cd10e0a339c59b8b3911321a34012891f011615045b487030a2e028c01a8dc5168a356c2dc8dcd15ee068c12b800b1e26303c7498f7d1eca01fc6d78861162228ac76e828500ba1fc4004405d9f4a11ac02e887f053e08646b7870d11a9023e59d8105015501fe01280a3168a00241fb8b430482069c118834b03ce07941bd402580122cdc0008b4303422cec01280991ec900965a280010016022c0518b37014e3b54668870519ce2ce444c868d0f7206846b788e50332139c6f78b6905c21c0c28b8b3b00fe023c0d18d5b00120fdc7898a670176303c5868e931efa2d0c1128883015e1624515809d1dba099423585a50d860094215862f0ac216ac1f08396814f00243f88fa480ff000459b8b4502de01fa051c001167a2d1405180a7141a00aa053c001166e2ce45a28ad7128202ec286834c814733446738b371672226434687050f7226742738def16d20b8404587031daa145c6ad8001167a06846b78b3b1b863a4c7be8b4300123c4c0518daf049a023c13981a31456095c76e8285014e00243f88fa4814f017414f80a708d602647b240a79f223e4c43f8a25096a08e412240a3968a2cdc0008b3d168600240b780f100ff2d140048b3710921ea4000800b181e2bcc5a186d515b201fc3fd894d0132199204ec00907ee000459b81a116760d2c1f281c30d5d00967c88f93144a25e459c860f13c6073433b80248133028429780f9116e04fa04acad71282274445181271346232407d408f99a2339c117408b8012256a03fcb450f522f3a005c07f011602ac0058b45049a2b5c0008941166e28c43c789f10f12143459e827114ce) (ReplayFast.packedGroup 6 0x199c26080af11e218ac49189050f0a215c11c8e9316d2001457b88c71086261c0268b53142a00e606882ed0085005e0188ed515e63ba429d801b000201bc57c8b410bb237bc6d78d5b04ba090c023801f06960fec0c789f114ce15cc3868ce7020e1e145b48445168635bc5c880170cba210c7b280f71efa3c4c02a89f71f223e4c25b854d15e62d0c0238031069600041fd806f031e007c57c8b4114ce27c47be80f71b5e006c76a85d91bde356c2b9870d19ce041c6b78b9104ba090c3c288c90d1e00e45b48f911f2621fc51280a70472068c0268a15008600f406840559e2624ec0d1809c80a7069c2b240178152029c42b8017015d00f6000806f1b5e024c5888b59009e370a01cc2dd007100c600f801b01ee2fcc02a8b41167200c401e8053000201bc12c81c3024207ea02ac9f10f1e02fc4a4805480630004040801b003e23242a6804714da2d0c01e84a5025e0004050805307fe096401883610502230c298804100ed00c61f58669168600c41c5845701cd00f6000805307fe2d0c02e8071036201cc1af8503010e00f40ee841905a60ad4048832505e20e3c1f5409180a60c6c043c00100e20d7c02983ff008e021c587407794ba29b43d285a513a20432038cb4300a6000402380a107fe22dc212405d8002020202dc05b00f601d403b405b92ea2f5403981dc80a7000400f801b04b22bc457588c914da014c6f787170f3e0bcc4f48aa91672259c3a786dd10762b14137857b01f214944ef83670b4e23d404088f880a72ce4000806f1b5e006c00f883f0a9a2bcc023804f1b86215c3ea88c914da096423b8853124626f457b8e7f1ab6097412184e715fe1e145b488cb17e603dc02e85f901221f544648a6d000201bc12c801b003e20fc23b8853124626f44958af306960fec0408daf0a9a011c0278dc310ae2fcc07b805d168217e473f8d5b1686115c554804100a639fc6ad825d000201bc6d7824309ce2bfc3c28b691196006c46f8d6f0bf2007c02380f716862bcc27c8e931e26196c054805a80a70c9c4ba834900e2014c1eb409194ba24147498f1300b501764f8878f017e25243d2404f94da232446f800104b22d0c0d381ef027215941388b1f0ae613f45a0845702d6013a00fc01b00022bcc023806f04b222e403288df1ade17e473f81a71b863c4c58b8def161a36bc6ad825d048603dc7748f7d0a760fec1a5847719ce21ac5c881071d261e1442b800516d202a45828099130e272c0268a1505da010c0688b53003e3b545d780f90c221e5c306404396fa1dcc02e804305990236673896902222bdc66989d10215021e59c801310be034a03ec377013901c612e824309ce2bfc3a08b6911963c4c20d8e9319ce032c02dcf6716822c14774805a80cb0ffc5b3406387f60de2023c01b11be2cea020c0bb16d500fe157897c80372ce4464804713e20d2c01f801b061e2c9c000403f96762a0c2db870d10d20a1c04887eb04fe2c34077852500c5006e00d8b43003213ac0af834b00022ce412c854d00ca02042c083fb00e20bf418684c9097a046c4738183022a09a445c871712ce25d40648041007e0bbc163828f00fa0de451981dd0a5a0f0409e8197068e021a038c00107f61092032c01b02be0d2c0238001167203dc5f989ed110e0c3443381830dba040a00dcb430032057c1a5804714ce27c400088c91672096407b8bf30a9a10e413184d700962e8c1fc8ad700ca2d0c21c815f000201bc12c830f003615bc03d847b08f2267c066406580ca0c34433811b030624e413487170dba23f443a815b157901960008b43014210e40af83e30ade11bc45382bb039e239c1d280750a05011e00088c916722fcc2a68b410e6629b4025804703d227f4158806506be0a043bc862315be07ac00d8b3b1506186a032c00100ca221a00dcb430872006c19880ea80cb00045a08ba30096011c3898bf313fa0ac40f480c1017a1ccc536806f04c62d0c21c88c9167209642a6830f061a1334079811b0ef2239c03887bb030601d42818203162e259c04f808d0a3e2cec00c801b066221d40ee887312ea04ec20284fb101a2b7a025c06f04b202041fd834b0b9222940878425071e0192023c00116822d0c21c88c9167209645f98047162e2a94025815f0fea2dc459d404b8f76001c1a5404780022d043998b430872232459c8bf3008e078436e804b14da0d6c082830d0982109420285ba8097239c0c18a2f11561fd413b8b3b000e2aa4025404780022d041318b430872232459c825917e6153447e80c30422292c38b870d0f762ca452183a91676001c0d781b109d6006400d826917660a043bc84cf07ce011c56684d10ef6055407f83cd024d030e0008b41168610e459c825915e22bac2a680c3080a27244e889cf084a0c3c18684cd0f76047405083310ef201c409285c2818723f40008b410e6629b45a1843911922ce45f980c303a204a40af87f5167604645b8412983c600045a0873311922ce45a18bf302520c3c18687790306028408c4129800210941fd4127846e0e22092c07512e9047659d84690d55030e4fd8a5f0186050447d88f482370c3c18684cd16e9046636e8a6d162e2cec0e58a6b0a3e2b7c3b685de822b2d0c16980b1093504466738b391b5e029c57b8195045228da087c1af1641042e1148579038d04266d78bad044e))) (q (q (ReplayFast.packedGroup 6 0x27c42914021899a0c3c1868001030600844fe8b390dba23f2010c30f061a239c000825904a609dc0c183610a2a301c0138b4301e62cf400b87b7009220d4010855911f900860f486e50041009e187830d11ce000412c81830a2a301c59d8b01167a02ec02440218bee1de200cc0190c422cea00cc0010032009c59c807d168a000401680211b0636143ce8793033e01843cb80b304b2006413b817f10521eec4558b0f0eee02c44738069167a029458683e507c6274c20183f50bca107403d8b4f01aa07d406f892f1061009e01381b5105e22aa013cb3900fa2d14000802d0042360c6c2879d0166096400c807301622e1c58b8b0d162622e45878a2f0eee01a40528b3d07ca0f8c00b89d30bca009c03d40738002006403983a900fa2d1412c87e9167a005c59c802d1b0636143ce879701662c34589807b017a0a2c5a8857b081e03ea039c07d168a2c5c00c402d8042000412c801900fa2d1458b88b9161e06bc0398001016200b43f14073875200041fd808100c20acc19b85c906960ce4209837f0a4e14b4436402180c2000400c82b3066e02fc58b8b0f0196360c00c80bf162e000406283a902ea09ec0bc88ab035e303c5678d850f26067c19b8b43073e02bc01080c70ef601cc21240cb81020fec2e4834b0672221c1c0841306fe025c293852d12be21b41d4407b94da232403d40c796821acc07a40af866e02ba062c001003202fc60780b314da096419b8d8302da05cc464807b03d62d0c1cf80af815e12d420c80f481873df402140bf80fa2d1205ec603101629ea03dcacf1b0a360c3c985cd0dee0c8c202807b052e214a05dcb17148502ce0008065016601f45a240b38002006458b88ab0c422cea058c15d0c422cea00cc0190c422cea056ca8b015a06a203bc1b3168a06d40d380b3006d006600c807d168a01dc5a089f114ce000415983371b0a02ec03e8b45168227c4533800104b202c42b940bb81020fec19c834b07022a2c26089330e5615ca058cb450e321c4c02988fd14622cf203bc0011b0a360c3c980b11686028405e807300ee104c2e44077817a23345a18019000202c403e82591b0a360c0cf80610176151429c8b4f0a56100c03b84dd017e0202039c8cd04b22b3c05786f903d601ec03988b7038e2064536889d12461014060c0db11e102ee00082590662115c05d8a5d10a228840ba816d04a502fe0108b4305660cdc536829710a624ac1eb40bd808e2d0c00080b104b22b3c6c28d830f26067c030833701862d0c00080b100fa360c6c2819f00c202f405d84570662151429c80c0817b2d0c25182d3000209646c180c508ae02f405f8252818b0064000879f1155030e057807b018607ac21288c900ca146a061c2030466109456680c1080621b420e84f715f503062128acd0dcd02fe0b68173092d02f60ba8179092d02ee5a281b5034e148c059c017167902c6159833710f101764f188928033017403e8b4506c22d0c00084eb003209643d58b3d002e02cc6038733119202c422b89f11682098c05e80ba81672d14159833701020ce41fd88c506fe2d04287803913e202ca058c0b30a450176000805d0f562cf202ec25900fa2d14464801700ba115c4f88b411686098c26b84eb003202c405d80bd968613ac05083371b06046c3bc817500e60a3205dcb431b0a360c0cf806105660cdc2128acd080a2d3c45d853903d6055202ec64b00ba2afa059c049157d02c619b82b301021c8a04ec0471b5e339c4b48857018e202204cc2110e120922049c00d00262c6a02fc37f12ea017c46e4089962e051203ec07d0d6a2d0a03ec08900fa23245a081b30dc22d0c20840919506232452c408986ba02245a086b51685022603e80010ec22cec38687df11a9021e06b80cf1682084436780b302f501f65a1883880ef100c12f4071831a042202ecb45002e0222024c0491689015659e87ab167605940d78a430a022d12024c0170d3900c603782590102048429781fb03f206d40d38030808f01bc00040398a5e0eb2018c23501d9008e47381fa803f239c4d581ce8037068c0268a15012600e200bc01f1ab60974000806f1b5e090c27380470036096407b8af315e22bac5f9854d006202041fd80171cfe237c4648a6d009e0a5c6b78dc300462aa44f887c516823d9c031866705521304057805511e218ac39e89271246249442b8239175a232c0248def0e2e2b143a78b3880933b54774853b15ee3c4c06e40238a9a2bcc00d8047003e005c0278dc311be35bc2fc8e7f00620d2c00083fb00de020429d8ed51ab609746d7824309ce03dc7748f7d16861e7c6f78aff1e26012400e802301620f0c2888f9119ce0b6c7b2810717223a4c3c288570eae2da4054807c80933c4c6ad825d000201bc6d7824309ce005c73f801f00361e7c6f78aff14da15cc46480470d2a29742a68af3009e370c46f8d6f04b200c41fd8081052e17e429d8ed501ee3ba47be8bf3007a14bc3e28b411eca01545b488cb00e2017404e88c70db6106c4898905079623c418483050286012431b40719dd214ec12e806f1b5e090c2738aff1ade01545b488cb10860ddc0628f1306ee013450a804301a22d4c4c383591d2501262d58277009101767c88f9310fe2894315823909b1015612187850e822efc315403d8bf239fc1fd80810a763b541218ee900c6) (ReplayFast.packedGroup 6 0x2d0400080190046039c00c801f1ab6097459e800f0486370c01a807d00063a4c00480051ece2d046f7801b0e2e033473f8ce90bf20e740838d6f1e261e1442b8b910e7a01c43a98b050049008e57c8d5b04ba090c0018e93001200147b38b411cfe17e41ce8aff1ade1d5c315878516d22c147898024803f2cf4007807d0012007c6f78717019a2ce200fc009003e0e746b7401f9b8600145a08d5b04ba000400c862b10ae2be40028b410a5e000404080031d2639fc53688c9130e2bdc1148579064626a4031401b800a2d0457c8000801f039c6d7400d9ab6142c32d80fe800701f4000800516820d2c0418a6d12fa0adc73f80810a5e0fec1bf801b1e2600247b38d5b04ba00340078b3b1ade03ac07680471b5e006412c80230ada239c315801f0246118c23a805f01ee01b43c281e301ea27841c380030e7a37bc5b488cb0056370c59c8ce71722029c5ac8877004a165c58888c901ae08a42bc84730f4900ae5a1813904162562007c00d069600040028b41010629b44be84c1003614bc04083fb01ce0964011856d11ce03a402f865f119223b2006c00106960fec006800f05f100a612c80fa803700145a0800106a600fa004c07d009a0004330806f1bde02bc0438103161e06d40d38b3d002e00f41d48277001200043308b0f007a0ea413b8103034e2cf400b81b50ada29b40028b410a5e02041fd8259010e01ec1b080b906f6221c4158083007e13042f2818308b600ac0148923008a032435386550cbe044c24640098cae356c12e8daf0486339c083878516d2069c6e18857088a2ce40008259000a2d0404080fb07f6006405e8d6f1722028c5ac865d01563df40d381b51e26001476a81a3003605c44dd8ae708be010c05b8117000200145a08f13008600c40da81a7016e2cf43078775017a15b453683fb04b20a5438983e101820194004808480373b540d18ddb01b62c4477480590035013605e8b3a808700145a08b4308ce3df47b38ed51dd214ec045403d800209640028b41010203ec0ae804d12bd001601e807d011a3df446485f900020354533857307f6024459d8103035e06c40da8f13010e01ec6b78d5b04ba006431580471b5e04146e18857167a37bc075878516d209640408ed50a760d2c17c85c900ca10947498005118e39fc59c8ce70a522e44054898716a60a1450a82ed0086040406887bb0722257c04b8a32807b02446b78d5b04ba01f406a80190c562cec0238daf14ce04146e18857167a37bc075878516d21114000825901023b540b08f1307f600f403d80870176293455f83a9012606bc6738277172202a432e80651cfe17e41bb853b06960be42e485291d2602544c38b53050a285417680c2807b01f4389871901aa042403b80b3011a299c0488b3b020a2cf400b81b5153e00041fd80470ca202b401c8f131b8637bc6d78d6f1ab609744648a5d1efa01942b6803c8213024459d807d01aa22ac0004105834e040e4558000812301f40468a670e1a0242012ced516863df42338024812b39fc59e8b390bf23b5404a8e7f167217e476a84c106f607246ec8af7130e2d4c080409580560c8402289270546036c57b809482032cf406880db008a0e445dd802a81ff215c054404f80fa013c5a2405f80be0dea018c0ff00622d12009c013102501fe59d872100fd03fe12c80e70e3d01be0378000804b01f40124085810a2cda00fc0e7003d02b604080ad168900e6290803881fb1f7c04640fb81ce043a07cc0170e9903de07381fe81eb06c428140f3808e042201ac0fd006901c66d780708183232453680c081df21a443e87ba818f005c063874c81db011c3b240eb808e36bc2ab40e780de000206fcb450f8614da010c021168902260448b44817702ec5a2403980722d1200bc017168901060208b4481b703b45a240d7902a2d1206ac5d91689034e2df8b44819f147c5a240cd92ce2d12065c5011689031e3b68b44818b22e45a240c188e22d1205fc553168902f646f8b44816f16f45a240b3816e2d12058c9fb168902be6078b44814b2b4c5a2408d93e22d12043cb0d168901ee5898b4480eb27f45a24055967a07bc02a877880d32cf459c860300d21a6a036c06d174901ce18786bc80bf01b402f406982021902030c88103d90136181803e805b284c5a2402b89520302011c259007e008a010c021005623244a38949167608fc5418a6d08e100ae0108949005623242df86dd167100ae010894100023c4c1b088ab161e06bc35488c90056285401688df1add00b66f7800100de36bc2ab804d0f82000445581a71b8601bc6d7804d10ae01946f78e7f1d262c14000806f003200b2015c3611282018400088ab00ca2c3c0d786a9034e370c59e8def00de36bc67385f91d2639fc470824301fa2bfc3ab802b16d225a43c240619e261d8c4ae8021000222ac03288c90a2a01ac514856c809b00643158d5b04b901262ab8785107d00b62fc8e7f00021f54046898713960132015c5f91d2639fc7748b05005614ea010c02100020d84443402780020d8444340218002096428a830f061a239c0108b41004e00845a0850106c2000433f8b4111460c3c18688e7119a096460388ab049228bc46c827713da29cc1fc888100ea1aec04388fd019a2ce404f85b50b3a1e540ab83450c4d009e59d86af16022cf43db8017162e)) (q (ReplayFast.packedGroup 6 0x1eac0448b430a96013a001c0010696002c001804b110e01545a0400b8016000400380e7000a020459c885f0052096404483fb069617c40d3805e8017001c0148017002900263998000800f002403d8007167500260028001034e290c0088290800f002c002c00d001200140038003167a005c0108019007a29b4039400d800e01ec59d4005800e001403d8b3a800b0014004c00700062cf400b8021003200f40128b430a1e00e4011845709022d0459c804100250016003800300322cf400b80091e26008401e80251ece3a4c2fc8dc319ce238401a8e7f01ce36bc03d80490e7a1d5c0078def16d2231c00289f71ade003400d400f800e232459c800f0002008459c8007167a021442f8a6d119200640018259002e182403e890f05320192007c6dd009900260008007003a29b400188c90012000400388c900062cf400b8021003200f40128b41112a00fc5a188ff0142067420680aa801300240f487130116241458786a910a623ac14085a70065002600388c914da000c59c8b3d001218240e885ab0b3a026c04540098032001c0018b390012334c01d89a68013000400e8def000e039c6d78dc300f601245b48d6f1cfe0964007809d036221dc0218008801f000400e8def01ce36bc6e18ce7001e2da400388c9083639fc0018b3d002e008400c803d0056014c12c8a6d00f635bc04e88770012007c02181af11d625ac017815d00660ea42d38a7b09da061c42940099cfe370c67388e1006a37bc57f80e71b5e2ce40078b69119617e400388c900062cf400b8021003200f40128f67168200ac02980451e26258c0048eff073601bc488891313363ba200ec019000e000c59c8021167a005c044803100a2021c36e842d122a244c0c94019967a00a40da8007020601ec59d401380022d0c05082ad07fe096402d800107fe007415a80810a5e187a003cb3900ae16dc59d80370026000401b804b1672015c2db8b3b02be01742d98733167a09640778021002e0d6c22188c9000e0224042802d00d2182414c890f003100de008800116722cf412c80ef00ae16dc59d815f00ba005c0108b41006e011c0c1883500d2207c419873317a20fec23b80e100c1015e0008733008e2ce459e825901de008400b80571676057c02e83fb00221dd423b80e10306156c0318057167600440094063968200dc419881f00c1004e0008b43008e154413d826902be01740338b39167a0964077801704c610e40508281039e2e8c0098875013e18041cf40578e1a2cf402b86e30002018c54188c9008e2ce459e825901de00841fd801101ca10944738085099a290a02bc00116722cf412c80ef0022015c000804711ce2ce459e80171156062436e806b811201da033c067167613ac5a1406780022d0c2758b3900c616dc0338851008e2cf412c80ef002e0fec008877501c2239c2ad80990fcd019e262805c80c700042c0405d80022cf40da80291485011e000830f164d006e00d8062803329b4032400980561c6459e8017004200b40298e7f00f603b40738daf1b86012439e8b69119635bc53687d5008e3d9c5a088c9003218240398f13008a258c77f8d5b001a196c036800916b23ba44fb805d00d626f450a8b1100cd011659e8017124a249c418869b008a27943264073800209641db896d00e500366e18b3d0019006e071801a80e711dc22d4071861a1de446c811e80cb0004191885315be103414b403980020964032402180720084001406580ca010a01cc00106c2096401c895d12c20bdc23b8a6d08b500e6000836100e6004447388871672012c01c8b4080c32ce436e8b3d005229cc00b83cf0e8607b403086c903ee225c0c9403980022cf412c80ef01ce02041fd801701fa1334521807100522f242f8805e802b022401c40118002004400a830d0fc500c604480750061019e2cb807900ce03c4142407d80fa037a045c07d0181022603e866080eb01f403a408780fa02c2042c07d018d020e03e80ca80f701f405e405580fa015203bc07d019d008603e8020805b01f4016407180fa02ea00bc07d002d010603e804080df01f406c406d80fa0372035c07d011d018e03e806a806f01f401b405980fa0352029c07d0d2d014603e80f8809b01f4069404780fa28c2021c07d018900fe03e80be807b01f4448403b80fa1adc5a2403180fa148a015c07d014900a603e8398804b01f450c402380fa192a00fc07d00f5006e1428a14801f2384121868d0f0900360238daf0019002e0d3810280130ddc294400580b2184c29440038016002403e8a6d119200041fd800516822cec023852f0102000c12c81a704e207ec02981230ae6115c0078047070e02d4028400f867600f40f183570d8a017c4c18b38801700241ce400380120e746e18b3d01ce36bc0028b410002000c7498d6f0016006c0058d5b001e35bc32d8dc30a16002459e80e71b5e215c000808100fa005c0018e93000a2d046f7801f0e2e006412c8e7f16b229b44648907011210b44c38b4308ae01d4428881716720fec2b683d304d625d420c85d30311006e006898715f239fa005c0031ab609746e180350a161ee44ce800901ce36bc42b8d6f0cb603cc0058e93000a3d9c5a0801f1cfe17e4582801a803f00040028b41010200a4007808300760c0a00dcf130049003e00f800f1ab609746e18035000a) (ReplayFast.packedGroup 2 0x800300b2001a000c001000e000c0418b3a800300043d580048007002c59c80050002001c0018b4316761c8454181ef168201fc3aa813b001a002421c8071119229b436e8027084a01ac4e9807d15bd003600380890859002e0008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400a00000002000000000000400000008a000000820100044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400a00000002000000000000400000008a000000820100044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400a00000002000000000000400000008a000000820100044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 44, 53, 59, 85, 87, 91, 122, 173, 205, 207, 218, 230, 235] 0x8400400a00000002000000000000400000008a000000820100044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

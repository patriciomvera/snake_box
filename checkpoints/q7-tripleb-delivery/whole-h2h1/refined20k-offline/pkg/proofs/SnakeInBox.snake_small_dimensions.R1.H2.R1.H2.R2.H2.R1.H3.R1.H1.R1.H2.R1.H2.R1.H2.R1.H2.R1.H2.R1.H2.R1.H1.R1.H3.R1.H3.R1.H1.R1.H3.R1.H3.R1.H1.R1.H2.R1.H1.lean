import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc35867) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc758af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb155b2b4)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe9dcc252)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x120890)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a22c448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb956b236)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102169) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x610a212422843084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11f88e)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb5563234)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1378be))) (.fork (.fork (leaf 0x105145) (leaf 0x1de39c678c7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11d80a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466891)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x6b056)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc3d802fe)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc29833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb836e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1941a825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x107147) (leaf 0xb355f2bc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba15429845) (leaf 0xcb58f240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba354668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1288a0)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c436851) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12581a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbc5712e0)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba35462855)) (.fork (leaf 0xf61b43584b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xc758730c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec568ab)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe2dbe37a)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11b806)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc838e)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x143856))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x104a07) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x85)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466891)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10813f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x101147) (leaf 0xb255d2b8)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xeadce252)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xca58d240)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe45c1380)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x108a0f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1161ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10615d) (leaf 0xd95ab248)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba56d236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 11 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235462855)) (.fork (leaf 0xde1b43582b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x1762bc568ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc6d8623e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5382f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11518f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea39452865)) (.fork (leaf 0x106a0b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6565234)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe75c738c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c72869)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x2022043f871) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc4d82302)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde19c17827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123896)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121812)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3946a8c5)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5250)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c434851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2fc5788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f195) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xdb5af24a)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x101153) (leaf 0xc8589310)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf37c)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x124898)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8569236)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122894)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x138840))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee3cc738e3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc39837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xea5cd252)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c124e)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x142854))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xb9d6c236)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x104151) (leaf 0xc658523e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c578a7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea39462865)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5d64234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be35c63897)) (.fork (leaf 0xf61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe75c7250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b124a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023c460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e234466851)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x73066)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc4581300)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123816)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11a804)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436831) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023c4778b1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61b43582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc7d8830e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe35bf24e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x102159) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb7d68236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x122814)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1942a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x129822)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f43d86d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7)) (.fork (leaf 0x1131a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf85e925a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c234466851)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdfdb824c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd259d338)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x104147) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61bc3584b) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x128820)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023fc778df)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc758723e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1622bc568ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c45788f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ca31452865)) (.fork (leaf 0x10a177) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149862))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x12b826)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d432855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10317b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11f80e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd45a1246)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4d62234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0x103145) (leaf 0x1be35c678c7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe65c5388)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3d479873)) (.fork (leaf 0x115195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10815f) (leaf 0xdbdb024a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac2582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10c153) (leaf 0x120810)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac578ab)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe3dc024e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb8d6a236)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x10ea1b)) (.fork (leaf 0x1161a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe95cb252)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12689c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188414a42978932283204cca03141215ec04c429593fe14e4496864485270ee41e0809707de06a2148c9ff0a6e1a1c326417f906a05fc41d428f940626ec378428d933225fa145c08d04ca03a2144c8b91176069a13fc7fb0fea06aa13dc5370ff61f3213cc8831112286213ac9cb140509be422826e84e721cc4368a1884bf097c411826f909206aa133c67f152619e2131c117023206a212fca07103e063c411425d862e0c540d2425b86d62192127ce7f1d1d079e0f38cd68493079c66a423f83ce334a11dc1e719a108e60f38cce827f04fc5f84237827e2fba11ac13f17d908ce09f8bea846304fc5f441c5838a2f8a117c1c517c108b60e28bde845707145ee4229838a2f6a0e3c1c7178d089e0e38bc4844b071c5e14223838e2f02110c1c7177d087e0058bb6843b07a45b2421b83d22d8a10cc1e916c1085e0f48b5e842b04f45a141e183c22cca109c1e11661078e0f18b2483db078c59141d7962a07b40eb8b06842307b4581420f93fa15f2106c9f90ad5082e4fd82c0813327ec04c403b93ee00ea104c88710bd081e33f8a7f0cf9081634185d50c95080e6758ced04031e7c50441e79996000466641df8dfa1bfc38087030356077640288091431076602a8a048107020c03d41c9917a22fc0d341c7977606cc5de41c597ae2f640e1c5f3140504fe5f281b717cd040e5d48ba7148a2dfa07ac0f51725002e0058ba3172604fc00581db03d22e8c0818b5516ca2ddc00581e9027a2e8c0818ba517162e345bf8b7316c608045a9413f96d2290c5b5410397262d2c51c8b4c8017080c08181e916ce076c5ac81e71692078459c813f038a071c0e481d90386002c7468e8b1591002e0058ad68387070c57241d983ba2bba0e4c1d915f9071e0e48b0c838b071458e413f83be2caa081c1e903b604f40f081e316f62df45b48b6b16ca2d545ab8b4b168a2ccc592810303ae071c5828b0716022bd409f8af282072c540818b0e840707a40ed813d171e2e445bf81ef16ee2d945ab820196862cec51a8b3c83df2dfc5b48a3f16d507b60f68af1035a2bca0f6c1c715e907a65ad81b516b9076e09e81e7168d04f60f481ed03b6075c0e38b1716322c445828b0716022bd409e8af283db078c59341e983c22cd20f3c1e703c6077c59441e783c22cda0f1cb1f00062c820f0cb2d03622cba0efc1c503b62c6a0e2c1c9038a2c2a0e4c1d903922bea0ecc1dd03b22bb20eec1dd03be3a2c7448ac683bf002c56a41dd83862b8a0edc1c503ae2c220e2c1c9038a2be20e4c1d903922baa0ecc1d903b63a247438ac483b7002c56941d983862b820ebc1c5038e2bda0e2c1c9038a2ba20e4c1c903ae3a1c7428ac283af002c56841c983862b7a0e3c1c515ce071c0e48e831d022afa0e4c00b1599071e0e18ada838b07140e38e851d062b020e3c00b159d071656e81c393f62b62005c9f7159500260048a79001507060048a77001506fe0048a75001506ee0048a73001506e60048a6b0015001e0048a5f001500160028a29000d06de0028a27000d06d60028a25000d000e0028a23000d00060008a21000506ce0008a1f000506c60008a1d000506b60008a1b000506ae4fe89f9142906a64fd89f71425069e4fc89fd142106964fb89fb141d068e00589f30011068600589ed0011067e4f3800a833b2744005419b92d2002a0ccc7b5000d065e3d98006832b1ec4003418f8f5e001a0c5c7ad000d06063d5800682ff1ea4003417d8f4e001a0bdc7a5000d05e63b8800282ef1dbc00141758c1e001a0b9c60d000d05c6305800682df181c003416d8c0a001a0b5c603000d05a6300800682cf17fc00341658bfa001a0b1c5c5000505862c6800682bf162c003415b8b12001a0acc583000d05562c0800682a31584003414f8abe001a0a3c55d000d05162ad800682831564003413f8a52000a09ec527000504ee0038525000904e60038523000904de0038521000904ce003851d000904c6003851b000904be0018519000104b60018517000104ae0018515000104a600185130001049e001851100010496001850f0001048e28280088213140c004410789fe0022082c4fd00110406270800881ff137c00440fd89ba0022079c4d900110386236800881bb0de400440db86ee002206bc375001103561b9800881a70b7400240d185b60012067c2d90009033616b800481970b5400240c985a60012061c2d1000903061678004816b0b3400240b385960012058c29d000102be14d8000815b0a6400040ab852e0002054c2950001029e1498000814b0a2c00440a382fe001204fc17d000902760bd8004812f05e4002409582ee0012049c1750009022e0b9800480f305c4002407782da001203ac13b000101ce09b800080e302d4002406d81660012035c0b1000901a6057800480cf02b4002406581560012031c0a900090186053800480bf0294002405d8146001202dc0790001015e03a8000809701cc000404380d6001201ac067000900ce03280048063018c002402f80b60012016c033000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x84620a8bf883db085c2078417042607b4108842886d70dac502889514110e9e2bc829b0ae60e9a280c4ad097e26021b9c75d08590db650684ab06d901460d98372809b01340278051140a254c33a41438366060c0ae814289ff00244f542e580020b92102c20513fd0a063b08280832b06540cc87cc893f218454588688933283424f8a5b09310bee17d8a04816f06d405b449d893a283224ac495141913f624f8a0c87bb0f7450544fb8df2280a277c6f5140513ae37b8a0289d31bcc50144e58c9a27fa19fc33f140d138e000877289c306ec4b644df91ca282a0dfc1bf13b9137600287b689b7238c50544d991d2282a26bc825140d134e41e8a0889a320fc504420f8536083a14fc001053d133e3f88a04899b1fbc50244cb8366050a19ec33d140d0d061a08a0686870d0c5034347868e281a03dc1b100f500de0d6803687bf0f7c50543e787ce282a1f2c3e514150f8e1f18a0a80df000c03744c98366171a17ac2f51409131632489fe8987190c4ff44bd8c9627fa25cc64513fd12de0e089e485fb0bf450242f385e6281225ac83b141112be41a8a08895300244f544a592fa2832251c9851419126e4c08a0c892f25fc506448f892e283223dc1b10ac911de004850a88df27fc30c892d0c9108964ff86891266192210cc53b13fd078e11281e317622ea408f8ba683c711bc10c846d03c62e145b68217081e105c10981ed0852084457f8a2b160111be10c8b7f1706078c236cb69017e2daa235cca107a2327a234cd8f07263642233c731153a1cd2231c8750b362182230c2df05c2069222cca0d13721afc1fd4457984e1a2c614445392962442214c42916250c061808e5288a30c04728421984322e7220bc417167d103e2078b4e889f38b4717844f08ba282a0ffc1fb149207fa223c459088e285a227ce2d129a38ba224cc750e0a31da222cd8f10963642220cc750e1631da21cccb10ec232ba219cd3d0ffa34fa218c6f1140510be0728a3b01c510b62d2872e87c3115c502895b089e282a17cca030ead087e42388431431086e5018579051d085629987c883df187431281a683d317c433a41db829a0eb20e3c3511096281a0e2c2f9140904fe3198635034d04f61f08a0a81eb06b429640f1940617a437f86f4818f34f41878d3e801710b4217813f038a07845ea81c704360854005813d03b607a45db8ba717722da40f780f116d22e9c0638b3a81e32d0c5ab80f516d22e9c0788b4a81eb2d945a98b6316f22e2c07a8b9e842b08545b9821f02062e1a10dc21f0206086c5c58ba100162ee2217c41517fd10b66008c10844f10545fe41e1844e10b410c8ba103c2086c5c6442d976a08645cd8b9317662ea45238ba6843307845c48b8703de078e0eb8b6e83c3075c10a8b7483af0864216842f03c2078c21481d6885f105c5a0442d881e2d42214cb0f00b22c42003ccbd000e32fa213ccf9000a33ea1cecdc1073a36fa212ce23125e3892180c3011c9e12bc72643018602283220fce6f038239c210ece77001239e210dc21516f2087420781db16a9085610d841f082e085220fc40f16a5105e59d808f167910565f9863717e9080e504841519da33ac10182bd141510565028ceb0f3a33b2209c37d0525104650185f10eae1be2207cb4b05362d3215dca030be21d5c15d440d90f214c43e4440b8f961f4429b817b0355102643f887d1431100e0a881aa8803209450343fb92fa28321fcc05d00c207e21fbc07100d207e21fac913153e246a1f9c49b14190fa650689b7116225f21ebc8a91156069a1eac64713fd0f4e02782f287a31d244ff43cf8b6a09b407443cb87de0fc40d443c7940a0be451782fc878b200c40681aa876f282c03c80a307c50ed640f8a068767381447a8e068763249448943ad83f228c40fe43a987ce29341f0405980b2152450243a7822a06ac0028262874b358c4098d6487431a7434c8a188603393472783011336281a1cfc70d0e0e28621cec88d14110e6e3a287308727216442981aa871b1c4450c438b907228221c4c8b51166069a17bc2f714090e1e6168c4086f71dec4124379904e281a1bbc83f150620f21bac27702290dce2e885c686e338dc0dd8e3886df1e5c471436d870a127a1adce051c0e23ec47e81aa86b306ac3c0882686ab357c6ba41b99b9606e46e6435392a6247219cce5906710d3e13b810e869729a424e43498df6280a1a2ca0508aa0bda173c2e71cc50ce61738e60864f0c9c5034337837e286219ac8ef11da28620b6c9ff0c8e05b432242d985b2280a196c5d703550b5e4e282d6864f0d0c530834486431a143448a18860f38141f98e068603393425e8e4e85f71fc453f87ee85cf39740df8e5e85cb1dd43b942dd8896282a16dc6c90d8e069a16cc9b905af17c4378417f9406282414789bb02fe1bdc0b481aa85ab05840d5409b8d8a1b0c0d340198032026a169c61912390b4633a8a970ced0b3e3fb87f91431082e10582018402282a166c9ff0596173c2ea81a703561dd43e442cb93fe191454b864285330a6450142c9935626d450c42c5877a29841df42c38c421cda12fc25f140d0b064438868857f1d7439942bb94061afc4dc86f0856b24b430c895312290ace50282a314c60bda151c2fb14090a8635f8a0c853b06fc272429b940615ec50442998d7e0a3a14ac9ff0e8a)) (q (ReplayFast.packedGroup 6 0x84663a870f18ed075e61884568207075c0818210849f086429c80e483db093c10c81ec8c73346c698403181d200c407245dd941217745014637941604f453183e48c6b379c6fc46318e2606aa315c14d13fe14dc343846e8557281c3c389f70555189e043823d03fd17a62f484c48c0f07a42f886068c4b312c629461d98ea1c4c63b416989d605a421844ff929e13fa1dac92d1225057e1bc815f0769186e0e581cd034918464ff860f8a6e24ec2e1460d99b20aa466d460b9b6615f46da460999b21e1c66d45dd8ae612d40b084ea87db0fb42ee45e38bc617262e484c8843726ec2bc821b02d213aa303c1410cf917f637e85fc8c0b1e043e8819706f1180e53e87ce8c0313240d345ff84ee042a2fec703143117ee6c38d9a828b05440a2867e80fb01f403d45f98aee069a2fbc03f0075051e25c8147097917d6491892b143117ce23785e9951a0f522f2c94b03d117860e381a88bbf146c20b82e70a3a089c19c82368bbb0fac50b45db8e0206aa2e6c92d0c32252c48a45cb8c26185c0d345c798a631a22e2c537125a170e3e58aa90f9917063dc82fa8b7f1c042b984ea82eb280c2f386ff09f505ae0ba816b09f516ee49283598f0a053e3e4814f0fa1097e503825f04de15a41ac45b984de06ac3c084d68b6f28340e785b38962123a221c443087516c63a2859e8b47069c2cc80f48b4322f40e4813f01e9167e30a87388adf09fc386856e8b3b1cbc54c87348b3318ac31381a68b2f187c30d81a68b2714cc07a4399918228341cc88b71415164630d8050866b21bc43b83348b1f228c45281a68b1b1df4271458b8e7e188439c458986922a54275439b831227fc311839a8b0f1884493891c8b0b281c2588085067d160e50684ad03a6123a1cac397072a06922c0c08d067d0ea61d48a0a8aff063401b457d86c22204503457b94f6086443d887101ca15d60468a068ae322b445781a68adf0b3c383827e8ad7281c43883b48acf185439f87368acb18ac2d4872e8ac703b451980e68ac30224074440f9c12103a2afcde51bed08fe6ed8db7047d15766c98da48a4735a46c245199ad235fa28bcd431aad14560038d2c8a27345c69644279a2e34ca10bc217084d08e611c84268a2331ec647450f98f63252286c41f18c9142e6278c648a13313c6354415882a3102110c221183d141e6038c1e8a0b088460c4503980e306227cc4f90a32365227cc4f50a2e360227ac4f50a2a35aa27ac22d0a263562116c2030a223512101c0070a1e34ba003c203042e08b40038ce08407080c68c421789aa085c2868ca689ab11942858c9088cb10942848c7c884b107c2838c66883f107c2828c50883f10542818c42882b08c420a8c2e846308841188c1a810706c4008825d010508861148221181107063a681c110fe24e44d189e486e327844e7428793c215fa050c287014100fe232803e85631354158431389f20c4a163c4f9058d0a0e27c8282855b13d4156403d89ea00f20ebc1d70a4508460eb8b97042210945d7422983ae08a420f8b9886030dc4180451f86e2147a28dc51b0a3d156e7018e148ab3380470a45579c06384a2aace011c25154e6f08df08aa337846f7454f9b5e0e722a6cd8d1b41152e6c58da08a9336346cf45479b16367a2a2cd5f1aed150e6b08d768a7f34e46a7453d9a76353a29dcd3b1aa114c611d8d22887310e469241e79936079a296cc9d03cd14ae6398c868a5331c4643452798e63222292cc4918b5002e0058c388a472e5c11441d78a46075c5b8452396da2e1210ece67043908de732821c845f399c73542279cca39aa0f0c1e11845084e0f08c20801707840058c2483c7084c60541e18a46089c11b822f03c607845e945238426303a290c21318190876734821c85cf396c17343019c960c0228fce490601114672384508a3b391422843719c420dc228dce1f06e110a670e8428882f386c214440f9c32105a1cecdbd081d09266dd8248837336e40dc839d1b8906e60dc8dd08a3335f428bcd670a2b3554289cd410a2334ac287c2031a2908ee673823a887333a411d423599ca08d2119cce30465109e66f822c8407001c21c842719ba080c6774427884e33f221ccd071a11079e65681e6845732ac11542239952088a11ccca5042d001e2868239000e328c21c8cb2800f001c660450d991a142e63c850998c6141e6268505987e140e6158415982e08c61108c0484532eb41084221884a10541188229179a2eac1104415882a2fda212cb95083f2db45c041ed960207b2127caff03d90876127821d083e39d210ec21d1cf9093e1278425083e39ca212c21d1cf50dc61b88e35084a38aa1b8c3711c7d10a62148e33084a38a2214c3711c79105e20b8e31084a389a20bc3711c75103e207839d1b91103e0dc8dd4849309241ce8dc6849306e46e9423f847e0e746e1423f8372373a11dc23b047e080c67b423f884e341211dcd071a2108d611a823b040633d211dc4271a0508d66838d0e846708cc11a820319e508d62138d008467341c686422d845a08cc1018cf08467109c67f422d9a0e342a0f3c1e7045a10e465d422d800e3322115c249045610e465c422b800e331a111c23f044610e465b4223800e331210bc23b042e10e465a4217800e330a109c213046a078c5e8822c842710545fd4211842208cc1158223179d) (q (ReplayFast.packedGroup 6 0x16a42d381a681b7281c153834681ab25ec4b980d509e211d4246848b01b61bc450140db88ce1db42b580db0eae280a233c4670eca023434e8a068ad70234047856a890f042c51d810c85f30a6c25742dd90f621c41a1413d910e12ba03aca090eea122c23e80d503661d742d485a7034e121c23a876d0ede281424684e305ba1e5c3c48799038601cc03a8a0b027a1bcc22582f914061c2c14c86bf019a15cc27d81a9000606ac37f870f07591dd6245847d01aa06cc3ae85a90b4e069c24384750eda1dbc502834714121dd416e81c305f20a64419887110d11dd6245847501aa06cc3ae85a90b4e069c3b684e28ee71afc3b8c9bb130d0b7650487430f2e0b723b7c4e30f2228223b6c5a90366169c0d382a90ef60d1e503834714660d023aec0d508ea122c3ae808d0d3a0f941a1475d8d3a281a2b3c05506890f9643d886081ab03543ae8a0710e221821d1c0490351054e35f89b9130d03563ae8a07036616a42d381a701aa0a243bd84e30f2e282206ac15309e21d7427384ed08ea121c23e848d01aa106c1d182f907ca1acc2b389fe87cb16a40d985a7034e070c03982f9075a280c35f80db011e280c503892f10e21dec1bd856b10b61bbc4b7876e87470f941d184ca81ab16a42d38a0701aa15c44ca8a030d7e261c3798a0881ab16942cd85ab0eda023c06a86b305f2159c4ff476d8b5206cc2d381a7140e1db41bd476f8e1e13ea06dc7230e6e18544ff40d5941600540088149077e0ee40fb80d301fe0f2c1f883eb04d2098c50b80d501b6039c01782ab02260abc00c80988edb212c50441538eba16a40d985a7034e2824503877b10e20b044258a0506f2112c4b9815286f7281c438837a8ed705240fb41538ece282a09eca0b02a6132c04b813c8ed30a6c15d47678f2e138a3aec08d09e211d4246875c8ecb1cfc0a487228ebb27fc3ae89ff0d661bc4501475d829207dc1e8875d0d7e280a3aec2f90e6e18523a6c8ad0b191d0e3cb87428e97166c43c88608e9305241dc47438f320f723a0c94b0c9d1cee496891c8e4709b40fb4719812a098a38bc92d0f911c3614d81128d571d84355859c857f185415f470b8f2e1e641f3470790f621c419f4705834e0a243cb84e28dfb166c2d5811901d91bee3c7838a8df3165c39b46f7940a071451782fc8deb1d5c2b246f39376280a378c7570acd017e087805f02151bbe3e8814f032e06aa376c9b90949110e21e84428dd714840f08c37186a19cc28346e990f2218a04ac1f7012a07ea373c1c30be204f2372c11b023a285a1b0c36110d11b8e3ce86e1857a281236dc11f04511b66258833e8d27223c2d2885e8c1721ec1b58868842f078c60e8c31188a314c6348c7f1926088c11982170a2a347428b8d311a8e356c6b98d6f0a9236242a78d9b0aa236ac2aa82490a361b441738deb0d1637f419c8e0f082e147215fc5a5057d177e2cd8466889f113c2ef454f8c16153a11fc6930c1608fa207c44f081d06e630581b88a43183429042398c1208e2003c60d0c1207b40038d328467182411944658c1a07b42328c94846b182411a45318c1214c2109c60d0425078e30681e2844307b4306822083c318340f044f583da182430684f51afd080e306860903da080a10bc1ed0c12183410b451583da183430485148a1b18340f6850c884b18340f68424845b07b43068609045a355a282c1ed0c1a141226ac60d03da135236ac1ed0c1a119464744158c1a07b420a42318c1a07b411842298c1a07b411441038c1a07b4081441f8c1a07b420f8c6a8a4b002c292451b889e146a180c44f0601147e227851e8853113c2144417889e105a2a9c6930aa5154634985508493182c124439d8c1636c41ce46d38d263772368c6931bbd0aa63c382a9140d1b3e50b83ed087a0efa0c3c1a907960a9c1dd41838306061c0d241918322064c0d246cd819606a2365c9ff09ca2a3c1ea46c998ea091c63b46c5940e023425d833c8d6b283435f89bb09491aae35f8a028d4b15cc1c546a3940626e42f884fa8b7b2ea42de8ba68d4338147038903120a09e234fc1ed0c1a08c41c384568d3b21c443040e781ce28c4075469b9a52353434ccd311a26346a34bc6930c16378c6948d1d1a6235346ae8d711b0e366c6d582491bbe37ac2ad8de71bba06e46d38d971b0635b46ad863d9a92344c289455b889e37fc31e855b0a3e105c34ac2e70a3a0ce43454681895a073c1d643ff91ea0ffc505400b8c1a3004340800a8d27375c1cc8dd88c1b2f240a68bca889f113c5028e2f12a51826304860d140d1a2e736821c8d03078c0f045b98b72281a33dc44b087519de13f83c5056519ce22b8c028cdf112c1ee466986620cac0724045808a00e401b445f9212241c0d5444d88be113448a466586ba0d7c50b46638eea1e2c271411f9752047c5d3465f87e20fbc1e582630072158a0c0c18109b118163028a068817192c3e8840b031e0e2a2f9c9ff0d0e18642f945bf8b7e280a32bc18f02f6134227ec9bb139613f232ac19702fa1342328ca0d1376126a327c92d05a51936152829e83171f2c0c587c8853f0ae414f464b832e05f41c541818302136a324c6830bce19fa301c6030fa1191e18281a8840b27fc34185d5040a29f42724645887a285a27fc9b509fd190e34181aa8c7b383c70883071be637e231dcdf91c15) (ReplayFast.packedGroup 6 0xdac003847307f207dc0fc806b01c209441258111111628220a0c99f096d03861e8803e81af001c42f403f8e662a9c398400788e612241d684730912019c0fb8265091211cc03381f7020e312c3648c5f00d62e9c501823d048a30044ff83f707f206d423c84851916169c23585a50b52166c2d583d117262dfc5b48109007e0dac42e811102261d8402c8a2d050218543d382830c921aec27b846709e6035c3da87d5000e1f140d587d30f81001e003868704ce19fc33c8a0b03860f841ee86e1083a24343f083b8800f19240d5835b000e37cc6fa81e911ba198a003c4790c9206ac3e98da31b1e122461d81030dd6311c62b8c6d03c608840eb8c4518a61dd464b822b046a31a463f8c93044608cc690869f0a16144411c8d1d1a6e304c22b80071a9a149429481e7087214ec6a98d5d0a86351c6ad8d730a92153c2a88e550916390c23984850aaa1794215841d07720aa4271890d05a2070c1ee82f10a2a145c6b78d891b3636ac12486d11bd637f4707851f05ce1f6434540d793fe280c23c8473090a285c30a85e5086a10ac50586cf07ae161c4a98a050f820af41e380e107cd00fe239848907f201ac2d285ab0212019c11e859b002e21a443d80eb043200fc244847300ce07dc083823d07f201ac2d285ab021209142d385a90b362dfc62586c907ee280c62f846b07a221a443d80eb0432121423c8c3b0f6213346d18d8f19162da45c981030dd6311c62b8c6d180227fc5d381e30442075c6228c530eea325c115823518d231fc64982230466348434f850b0a2208e468e8d371a26109c6a685250a52079c21c853b1aa635742a18d491ab635cc2a4854f0c4239542458e431af2035c6c385171b3635bc6d58d830492365c3688da70aa606e43698ded028228bc50481150ec21cdc35d8467074a1e5c505844707da1c2a1d2cd8f09a20e9428c855d047e156c70b875b101e133c3db475b867a0aa4271838907ae1b3c50541419b46122423983f71b1e354c2358c8b18be312c61d85ab16d216945c981030dd6311c62b8c6d180227fc2cd8b7f00d62e9c0f1822103ae31146298775192e08ac11a86c918d231fc64982230466348434f850b0a2208e468e8d3700ce0fe4122823d140607dc08383d110d221ec0758d13084e35346ae848508f2169c2d487b11a92356c6b98d791b0e366c6d582490da2042406b85171ade360c6cb8da703721b4c6f685250a52079c21c853b0a8615242a785530432133450b81bb0c4239542458e43140a05042d485a714121e443d44141941213440a081a703661aec39b87610eb61d4408a802504ba1eec503403f8222044c0128a2d05020a1401f803a8fc30aa4271435b860e0d6c50547d99b2e35e46c142f19a520bc469347c39826115c3e147d59bc61f140d587d31bc61de427188c51186232425c821901d60d7430247d38f1228223e2c9ff0d0e14dc36547c382061bac6238c5718da078c11081d7188a314c3ba8c97045608d46348c7f1926088c1198d210d3e142c28882391a3a34dc0038d4d0a4a14a40f384390a76354c6ae85431b1e39543e1888714111f0e69482168f2b34f43d68d3e8dc31e5437047c187ae16323ddc873043d1ede36784e30712282a267c3d70efe138a266cda3091211cc1fb8d8f08d6322c62f8c4b18762da45c981030dd6311c62b8c6d180227fc0358ba703c608840eb8c4518a61dd464b822b046a1b246348c7f1926088c1198d210d3e142c28882391a3a34dc03388691a26109c6a685250a52079c21c853b1aa635742a18d491ab635cc2a4854f0c420fe408481f707a2280c11e801708f239542458e430f6a145c6b78d891b3636ac12486d10aa613346bc83671b06365c6d381b90da637b40a087a8899b04440898025145a0a04142803f007505065048a0513fe363c0da879109a20e9428c855d047e156c70b8141125a05b413f4141899a133c486890b09c605b41ea818f028206aa084c123021204423dacd3f1a7a0c243d9c43314091ec64ff86210b3616ac43d8d1308d6322c3648c4b16d22e9c6008b7f0b4a2e4c34f850b0a2208e42d485a70a261ec46948d2700aa044c08a8a0906d20d9c1778761142e1cdc35d84670f2213443d9838914160fac1d447b389c60aa4407833c8f6330044ff8c1308ae080a3d7cd3d14ce34fa186ca051a52144c6a48d5b1ada360c6cb8da703721b4c6f6855b047e157428c85171a7a34fc184830d142d035e69e8d3f01ae285c3d6c7fd061a28123d5c55d047d1ea64ff81a70d761e9e30a87570e6d156e6f4855a8f4b015408647a380d607e23d0c5a90b4e0e223cfc72f150a1cda3ceca030ae61c4c3ccc4eb152213ba345cda31b4e06e43698de71bf2382c214851d06721a2a3a7c9ff0a721d3c25c4793819e06a23c6ca0318be11246348c7e8db72dfc36d44d384122a1c16044d1941213442698a8314051e2e34185e70cf90b5e16b8a028f0f31d463b84410e2a28623c1c1a705b6169c397477789760a9c2094645887e19123bacc8518be31a23b7c87110c1185e445885e8a5f0dac42f40f58c2e14bc07a46e3842218740d542018dc6080216ac16909d60b541c5457590e215d23b6c0350086038a3b2c0b9017606923aecd9b1c1e36ac6fe82490de71b446f543fd90e215d416e40d587fa23d4505407580ea052406a89fe88cf)))) (q (q (ReplayFast.packedGroup 6 0x1a1c33c45ad8b5208222d5c6850d1209e22b6c0050355141e35f85068a4f19bc5054127824e04ac30985d10bd6149a2aec871093d0bf650282fd145e071204dc09b1405156e49089411239154e35b86b9034d026e18a8a0701361a722a7cd3d078a34fa058ca0508b60154179409b8b52000450489bb0162026c4c388bf08cd02c62408a09062a281c05680af016225cc4c589910a9e27fc438892d058221a448e8a0506d60e44179805900aa252c1ee8941038609e43aa86850cfd15462f784c88a9f18844ff4543940626bc38184ee87a332841368c9e83c30f440f0852b183907860f08c348a57309c6148a531825149e2b886008a2b12fc4ca83428a0f1d5c317872e85bb21c443d82dd01960cfa27fc89f1296249448e44d1941a09742d940838eca020a267c91b15362442266cd871bfa366c0eb86f289331dec2714485837211ce6cb8d99088a35ec28c446d92a60b4a235c9ff0d06175c25e42018402282222ec08d03ed111e445885e887331d41218c76883f252c169440b8a4e31b462f426184ca073c13041438292050a1fbcd3d101634fa1e3c54f078d0e761ce83c684670e742a84223844608ca1e8c1e1186d0f1e368855284771b446f64235846a182411d8d24876708d469043ab846a347a124cdad04910e461c88a0b12950e5650489cb14050e4622e8a0512bd058e0098162870304b4267437782321d9407541d1941a0744376437184ee1aaa10dc21b14050d6e1c0864c8107003404141f185be07c2186c89109fd0a762908506850f21d42ca8864850b044c520810c850309dc3d2424b9376126a10bc6b3092d084e50684f1091d083e2cd87570d7e16c2106c377141107c61c8829e83af36ac124419f80a600da0b1c395053d048e49685390f9104862e984c8820f22c4506401f938a007c505410587760f040a6892f097101ae0e7806a809b2664026406b84ca07ea026c6ad0ee1007e4e589bb09320dfc5064007804e166c36484891876312c292802715162e4c05f8b6902061bac6238c570a56148423c804d140621741b58d1303f20484003814d0042007c2358d531caa368c2458e4308e62dfc04382630442038c031806100ae35e402e810704ca09b41348a0918be27fc6008c8b110e31b434f81d70b4e16a40f38a051a52320c0a4850b188a14c402a8c970a22314c087822b047231a43b08123046a144c63f8d1f192634d4111853b0466346c34d8d311aba35242a18d5b0a8e35cc2a78d871b3636ac12486d10aa6067c08289ff00d624b43108162820b04143be877b1aca1a5a0cfcda31aa61a6c6ae8d291a26144c68d8d311a92356c6b98d871b3636ac12486d1029211e472a848b1c8611cc0cf8d131caa0eac49b829d0f920864075806b061a358c1958d64833f067c6b18d650656039c10c892d0f91067e34b806b125a04420b1c2190971044610c87c880d7281470b845508c210dc01b806b05e504160fe85970e6d038e0888a2d022503161eb83f4809b001c06289ff004e2a2c1b5814d0042007c0a480e309e216a42d583d104c604140138a8b00b2001c0a680c513fe038c278861507a20a442cd85a90b4e05240f8885d036a11e4245892d097a1a0c0d5804d125a16a442e81b5121a280c30a87a70eae07f433a817902ee1b7436f86ef07150136327894b033e19643298737009a09745048a070c0a16e43c0820d0fa215b40be828706e2138c0fe820f081606744e641058226280c02b87a7141207f44438001140a06942308437125a0412084c54f0aa1041601b82190595038e0038d1308d61b242448c3b189614946098213018a27fc0718c4718ae14ac22b8c0103c630746188c4518a631bc3ba852d0a62009c5458b9310ba07e4090814d036a354c23c8e551b46122c7218e17056a24b430c862b1a520fd448a874f06b6252c5bf8df504ca09b4236841f191612f463f85a70b52325c341865919260f5c11587370446378c11a81630466347c2338d3502ee14ec34d87d11aba0f142a18d3d042e317a062c027151621741b58007036a11cc244806500ba05244ff80c5091211cc02e8065004e2a2c1b5801709da13c42cd85ab0222044c043862701da0a1414040c59c2e0ad449686190c5628141fa8915129637d408280c50496280c0888059009e1d8412e8649141206ac2dc818b011e16b410c80ec820b06d41ad89ff18021224239806900ba01940138a8b17260484364846b189630ec6d1848b1c8611e464585a70b52166c2d583d716fe2da40848de3010e189c0fd80e9048a317c08282510f850a1610c80250bee0a121d2c21901d9095e1d98a0a84a31ed43ca8a16804f009c4ff424b84ae0944125805e84af019402e810d04ae044a0fcc1f914121114503434f822228bc08a405d80ba01840fd42f19b2e06e63698da703710b463a2803e857b07f4397428390e22182133c055069d01a6034807103f501ae05681a480cb019403581fa847b1a1c3214027804e2182071c4571869009e0038149091211cc43d8087004e188412980e11405009e0fd806b10f2038c074802704ba21c450341fd8d7a1aec0d3417382e606aa0fccd8f06ae3642090cba902422e9a0f4c0650f45035e42f88871411001e4ff86211406035c1b58007091211cc1fc81e900ca019c0fe80e104a2092c088888b141107a62448a0301ae) (ReplayFast.packedGroup 6 0x21b605980c905e90136144804d03b615423c6c15707e218da2b8c6bf0ae21e32435c0b301920bf2433c5a50fe521960c281a490c7130426387a884ef062413b826090b7126c55e8496909b166c398484b98fe08aa2b6c70f0ada091a2c4c58914051f5e5bf86788ec7352c2a246a38472143422485108d231e143e4416b941622c40b546078fae1f4216cca051a4e10cc3aa416b9406282c4dc85f105b21a8c303815902d513662e881b50a9d087e1378691043d060644489c30ec612a20b5c4d9030205ac0d5422f8dc6000c27c421d845e08723cac5a50f291fee14d80e282eb280c3ab86a702e9143e28787fb0445200e0af86ef06f11bfe1d98d348c03200c2a741759406179c37f817482e305c40d545998b3218021a4ca8306911dfe0db83c482a726540a94659878a1f1a2c7cd1d1a26196211bc5a90b4e119c2c7877f0ecd089e113823689b7282c2f884da8f1b26543b8417586922a0c0ba468f8f1a1ed2346c68d0d1e2862420cd130ea920fe537848e907b040c281483b9a961c2a41ccd790a3108fe5c9823f16fd07ee258808d03f51d6e260875a906f344c32c44858a4612120a9c8a102a5207644385e489b7282c4e2879b09b51bae6c48d9a8d8720746b14659884e1fa43a784331a52144a11ccc4b18be08e2296c8710cb20e0e54084d68397222c2d28864810700440098082824f04bc361812682870e0c0e58142846b14b411a41e783ce08d2298c52d0a610b9e0f38530845f0b9c117422785ce089a2a2c6eb0a891e5e3758d728e171bac6b841e183c21c2a115cc9904551c0e619870287c3081c1f047778c421e5a2ebc5d713fd0e064438a0506d6015417b416382520e02007c00f02c51aa6010801d0eed04863548120906b1aec45285ef0b2120561c488148f531b943d48a16905b280c35e857705af1d5c16b482783aa02040fb482581021c8a411c4ad091d20866cd8d791b0d1b56131810e80ff024403f42398daa08e240fcc7f0a1d11966bc8d82889f35e4227422388ca088a40dca030bde1aa4277479591161e5237dc9c50bb609bc37d48158d5a069a409c3870a11204643888688e9f35243a7480f8ec21cda406c26301c5085e1cc837f042d18a63168628901321b44428868900b09543974803836e17423fdc44918c110b63ac842c8feb08ec6fe4135975204d45d347f390e221823f8cc9704551fbe43d842e8fdb30c438147eb922a2adc48847e99a8e1d3a326c29b0c991f9628183868fc3074c0ea81a48fb30dac434444f8aaa361c22747d5839e322a3e9c38718a91f161c3850a88a334f469f83f7100e286219cc45106711f0e68e8d308f83360c3ddcd470e9e35b2182cd3d060a34fa28ec51d0e9d1d7627c80050dc51b8662a86e0889f1d7422746e198be1e3463486e08f6f360c17847b59926088a3d8c38718aa31a203fc07f00f5135626a823881ab381406a8e068baf1a0c2eb84c48f5f188439d47a984e2043a3d2c7a110c11e8e23388608f2f0f040e7872e8e9312b43a4479590e221aa3c9cd1304051d6e253849c8eab144c28b46ad8ef61d9a10bca0d1332085a352c6bf0f4d1a2e31086b30e6107460e781d11405132e0a484ca8cdf17ac264463d9412212435246298eae1ce2306c6210e6114d64ff86870a6a0f52090c6290bd6048222fc42908bd182608485548b2b249448e451d9a523474698863c89f331d41238c76808300e402043d18a3a0ce2143c5951116219a11fc88b050d07b66a9866f0d160f4411f860903da183427c8da48d3f1a2c337869e889f1ab422745179aa6145a232c66f0d1611922a2cd530a890d566a98354844319bc11044f59aa619bc34583d109e91436337868b0a191096337868b08491416337850489ab19bc34584d48dab19bc34586d4882b19bc3458414846319bc11841038cde040a1c3c68b070d1496345852480171a2c0058c4918b90b9e35682e686731ab419c474f9aa6356a385c68b188d1c0e3458c448dd7354c6ae4695897e12b424b4041808200da2edc6ff0bb508b62cd873884071a2c6a9866f0406145c35b822c88bf1ab428f869481ab03540da845e8dc33204625850a87ff1b741ff46df924e188448946dd932a0234503450f8a1e088a36dc0cd06791b4e0a485f68da3249445389128d9f1d64353858a80db01b402187928d8f14dc0d546c18f0a196235cc39907120f7235bcd270f5e34a2356ce55072a395a355cc6f0ee91a5e0e1839511c218da2b3c5671409091e123824303511a2e61d8c3d07831b0450143bd878229241de467f8de637f2288c511047119f628c87aa8cf319bc5c9811f046119d627181a6845319bc11486da8cdf2da405f8b6a8cc70eac69a440988121f422dec03505e908a611481030b7a2e4a32cca0710e20de2326c0590225190e0d482a7052518ae1118c7f1925088e1e8822284730f4411c422b87a208aa296c3d10a59079e1e881e684070f44101422d87a208b2146c28d1419189e02a85fe824322ac090462582960fc41df4613888a35ea302cc830eea112431245c38a6e170a2fbc4bb03ed0ffe25f899703ed035606a83ff035105ce0a381730979136e50584db156a137a2f2c87110d1174e35386f08ba334f469f80c70c8d16e643086c708cd0f8633f867d00b20f8417944e589ca29f425e45b38e7a1d1c50c45418a82)) (q (ReplayFast.packedGroup 6 0x586438886080c301842ec89270e7e12e44d2878510e214cc3e88275033205cc2b486d702c220a213ac8d907ae169c13b873080c3018445488ab08ce1fca030c92700c1097e14d838a80c30184278805508aa09d450487f300c21e1439e874709ce13b422a80bf04bd09d639b87310cce164413a846686cb1d1442643058b360e6a13ac8710b1a21a43ec825b84021f7c179419b830a015422a859d04b61d84179810b015a1d92030c061132a066a030c061123a09dc39b8670846f09d4504419b94061dcc504410b82160bcc02b80ad0155018602a84ad070a09b43a3873d00c2066c0c68055070a11543f08a031412207411b80ad05e60dac08842379412016c1b28a0b046e1fca0cdc385141206340c284d1070621c43c2873d0e8e044413c891d03361f42030c78510e2247430186910336086401b83051412280c3f9823700c2282a182c48f14120c14088838304f100de05d80368d0f1694367463b86aa151a303c711035512de3f084d080c302fc43889370f0a11540ea811106d6018434882b9043212dc3f043118e8e0c422c7c9490f5d160e39f85d9097912de055803681e70154079430584ba0cc436940c78fd2163c18280c709f214421d0c3c50f950e0e4ce88470d810d96506800f066d0d8e438886886771a1c262431b908e0c6a19bc7e11045016e02d8a0d0d3a16a42d38a091406072435a428d941a1acc146432f941a1acc4cc885a816f021c05b424b941a1afc125431190fe0c4218dc84304de14dc1d0431383721f046cb4311932212da163c09703e90ace3b0834e848309041d642b1901e042a157c88103e90ab606f80948557062439b425f841621c408887d10fb20e04441888910160cdc3d6420b9116169442f40fd941637d4183863a81e721c450487d110d20dac1c086070c7a0f12073c25f04de0e0a055c18d10c9018617982ff0ffa180a02dc05b017e0a0a02dc05b086a0182053c4ad061e1eb40d480f310ce052c1df40618daa115402a805b14122074438886906d621b441380a9095a0e1403082a9091e0cec15582ad063a0c6c0d8808100ae044c13181b702961084496814f10060854137852d0b7a1c8c1eb88d50b0e198431084bc80b7016c2cd87f280b7282402d84e709e212b41c286d500aa0aa422a881d10e221ac05380ab065e11e415582af055a0ac41638313063a0d9418d80b90102015c50180e706d60442073c2f3068a044c100820b023a04641318363036e1e344e2863d078a0c4421e86210c4a24dc11b80e10efd029e02d88711412207427384ed095a0e1436a805500c20aa422a858305e60d140538717052e039c310892d0fe608543e880bf0b4e1eb415980f310fa282c50183bf102a1e940a686bb0aa1039e504838500c212b436a805b103a160c38b829700aa0d1443884e709e213b4497843d01ce02fc43040e790e2015450180e70432037407e86ef0ba5039e15487c881bb1ea437280dd01cd1c5e02a845505e6029c43882a903a607543b281a5031a00dc10c87169103091412081a88b070dac088c87110d1016e4388a090daa0e14256805500c20aa422a811101560cbc40e886b05560ab418e831b03aa016c02b849d04ea160c1b588688b070d1417981130402098c50181b70c7a0f1449687d082230e144388a09095a015403082a908aa123c2c181d5103a0444438836b10d1044617980a70eca0694496818d022200da320cc010c811eb602a87ad06121ea243ec4a710ce0a5a2bfc15707c50ace2738a7109da01543ec87d10f920acc3d6821906121ea425384c1052e074c0ea857f03490e861d083d489df13a42778aa7140500ee10c803a90cf13045018a0b046f20d411b47c7810e03b23bfc0e9049e098c3bf87c6838b02cc06481c48c0f080430382f2904f074c0ea84608f9f09b43a280e48dab1b542d2885e8ddf12b41d783ac86770cec197848e8dab222c5044641853a1fb422b4061870a09dc31080608c7f21c43ec45c990ea1b5213bc4f1017a09da2dec14b075a028c1df40618d3a166c05f886700aa0aa422a887114061afc2e4886906d618fc3b0873704da1cfc50489bb103a21b425680610d7e169c2d482890ece119c0d986410aa10186505865908c20754040809503fe098c07180ed00c216f231fc8710b9221a41b58a030d3a169c2d480bf10ce01541548455090e043c14d811d0236282440e857110da098c256863f0b4e16a425689bb0d7e0a243b38467036617bc23084ef03aa090c026463f94161e34263863f0c4916f60d48845040216f232cc18503a60574265464188c20534413463f898219122e4ca030d7e21c434e85a70b5202fc4338055055211543e787610e6e28244dd881d0ae21bbc2d385a9141220744dd86bf00aa115414485c906d620422e4c8710552159c17982010c7a126423385ef0aa21724320863f0cb11bbe50586ef06d62042377c2f310fa08040da811701c60a6c1c58169125a1bba43ec4ad08aa21ac438805505520bcc100863d108a06dc3128677125e1f42422ca0904c606a4071800305360b54422838a8f9f1a745018a0908aa219c40e886b00aa21f40db87ce90fb02fc131810f06d620423e7ca09103a015422a87cf06d620423e7ca09137621c415484870ace0bcc14d82010c7a0e2c1e2826f0a6e1f3a43ac0b301920bfa3c6c78d1415) (q (ReplayFast.packedGroup 6 0x282450189bb0a0201846f18d29088a35e462f83071bea344c62585251726040c29081e118ae102c08f864118a631bc3ba853100aa368c22a82770cb2322c23087f1075634d4600853b0d3e1b8428587b51a361a6c6988545018e151c3cb81091b0e15546cd81d70de637f47078037015a038c08780910ec2022c17a8201056e211201bcde3088a282c1838df510e2344c69f86030f0200dc28885130a2e35bc6c18d970372379c07e84290602087419c840f0abe07243d587710d861462037c1c907f5017e2d4805f1406169c504806f0d762052037c05f00de001c2d48a0906c60dac2d380b7025e205205bca0d095a169416f82e10fc201542d380bf0b2e119c15881b308c2015c21a848e816b052423040818e6e1d5a037c0070b522834504805f0b4e21c438e88151532280c25682df05c21f840d98461104a05343d2855080bf001c02d85a90b4a166c506836306d602fc4388a0b1412280c40e84ad0cb21184040826d00de1ca40fe877b0c06017c1f8814b08420f0a037c0070b36016c05f85a5141a0d8c1b58a0b1412207413b808104da280c3d3405f85be0b8450687e100aa21c422a80ad01c6024402b808b052e123c17a841907920ef449b869106b20864048805700de08dc14b400f9416015439b839b0ec2098c02f82b70982131c00782f48103283416f82e10fc212b432c8461010201544388455012a02dc3c289370d2202d43e840b7886a108419b83bd00ae0fbc40640b5843203b4056c11704c6022c053c2b705e901be02a808b05ea080415b863d0352098c071806f053606f4325832d0979017e505805f021e0464131809f87960adc1f34007800e1fca030c14b07e20eea003c0070b52283450185a71412072435a40378d921b8c001860f07960ef2007c3030dc900260a581f4800f002400386a71405001e50180090d7a1aec35f84ad00c2003c1e0845510e200dc4348861017e16a4233877b013e13b4273836b095a015400386030fb60bdc04587ad0296090204fc36b10e201541c28455088610ec24e843f1412180c1c088150612218c5054037941200241e086bf095a0e1414b8237091e139c2768455001e24b443886bb00c2015440e88610c7e0bdc05f846700021dec256805501e61f2430181b70432022c3d68037048a025c0a483ac81170c3c323406184162822007c00f10e2002438e8860801f003c0c28a090416015440e81890c4600241c2805b08aa12b403080ff05e6080405687650156042c02b876104fa02dc3998a030b52058c0fe406186d60442007c009001e015422a8a09103a0184438836b10d1018607f856714060e140c2818d0312188c0308a09095a21c41e086bf0d7600fc14b848f08ce02fc27684e7083600043bd8097014e180a030c20b1411003e004871d10e22182004c009017e0582004ca09016a0e140308569095a040414d800900aa016c22a881d01fe003c07b82630296022c1dd400f816a15a402a810f001e1cfc13b87610c421cda004c4ad001e070439f856900aa01841c2805b08aa188c155839b0ec2282408d811d103a0bcc07f820104c606dc0a5809f077200242768477125e08dc18d838a8203015402d8455090e09f450480b7103a03fa05ac36b0221027e0a583b90776101c322400f801e02fc3f9400f9412003c08080570536027c05a856904ee12b402a8061070a016c22a881d0ace0bcc07f8201015a0b5c3b081730912107431087490b7a1cdc0d2826d008a066a0b9c2770b3a16a42d38a0310e20e14496862108761cdc2c88111034a220c4448173006e26c4138419b80ba06a2080c09f0ad209dc256805500c20e1402d8455090e1d8413e859d017e02dc07f881d1411027e1b58110801f003c40e8a08801f003c05f87f2812f1b040d2400f941215a404f805508aa03fc1c2805b095a01840cd83b9077a025c131810f0ec218841cd8a03016a040427680b705360bcc100856710e224b4088888311120c1400789b104e200da182ca03071618f40b4826f078a1712138c5b30432202c3e5419b883a04020b9ca03071618f40b4817304dd02de24380e304e2047408c826302960ee41dd80b70c8904060cd8101103a2822080c4550ad2015404f80ff05e6159c02d8061070a188405a8443087610fc0808a0904020a6c256838505ae1d8450184fd071605a431e817304dd066e05f87f282e70f14308410184ee12b41c284870ec209f439780bf01c6046437280b70776052c13180ff103a282207fc1730acd027e1b581108117027c04581ae816f101c08080ff080a098c05b81a8816b0e841828569031a28243118277095a015422a8871103a066c2b382f3017e02b405a810b01561f843b0808100ae1cdc071826d0e310e861b58110860b10dc182400f846e26ec4e282971416003c3f04305860a02fc3f943058ad2016c1c28a09103a17fc2b3805508aa0bcc05a8277095a018416b83050ace015422a82f3016a08045048871125a188c02d87610e6e280c13684fd0c7a108c1de83b9012e098c42280e3010e0a6c076816904320e82360c7e10eca01fa16bc4ad070a121c087805f05360464131814b07760f2c50582d7140517fe1b58110856317fc1584591870a06cc32c8815141516360a5824303e915a63ca8a0887370154133880f021d09d617b8173816a0bca030c62100c1) (ReplayFast.packedGroup 6 0x1172088c1cf09620252037c84f10ae286201bc77d0ecd004e00986bf1405004e27889ff0c2a00dc009812b025a1e0c3ab8a02806f13c437a8a028027282427889ff14061a943ab87470b3a01bc27889ff1406174c3528475091a00dc0a681c9002501be0378a0681a313d43d581ed088a3592037c1110c2a16a42d381c90ab6220c39e871d01a2262c4b9806e813f282c04f81a8819b157c2074097830a1ed2041c1c9125a11b203eca09110e083203ac2f9022901ce44382c10f221704271403784da02340fb4013811a004a012c21901d5004e00989ff08ea12342788a030ba61c8c352401585820a0a009c14b141200dc00a801313fe122c23a848d09e20a340468073004a025c5014025940a221c2d68361067e032c50186bf137601d43b280250362020c03e829b035212d425780030f220e4c0d385970bc501d650489bb0b5a221c0d9807506ae083425a87910bf100961318a09110e0d843b281a501d603a4012803904da06a442f806306ae169c08a820d0ec21e4437c4097811a00542458475012e0cfc43d886114120054245828d011a11d404b833f10f60b0427889ff038a01cc00980cc838b26ec35f83910896282c30a85f106de0a8a066c48b08ea11f42468a71019a008406980c1050601d41f3846101061da2066c0bf141226ec27886bf011a27fc23a847d091a29c435285d30eae09b403481fb0352081400180830f3a0a6c120409789e201cc04689ff01960ccc13180cd012e02fc1e786a4819b13c44ff8a0905520a7c009847d14e203341228764819b0a3403980cb04c613c44ff8333011a03a413686a4812f1afc2ce875680e702345048037002a004c4ff848b08ea13c41a38343055221ec1608a0514060a7c4348a0913761afc245808d08ea0d0c43d82c1140a0d1c15489ff08fa29c41b580cd036a045c15582e110c2025c2d485a7036601cc0e242ab848a1d9404b804f0b920bdc0898761053605a41e28602848b0aa44ff81b300e624b410a88610b4e071623387430ce903361b58a0913761afc1608a05055227fc245847508fa123453880750eca071423086030106022c14d864b05561afc02482eb0352033412242ab90da01ec0d482630402000c087876105a9071650281c505060e8a0e2c36b140a0aa40e282f703520c3c30140cd819a1b9a14fc6bf0896282c30a82a30cde1bd40968704851f00e437e428d8b3621e4430420584c627fc27880750352069401c80ed04da0a3201bc20b1411005600a86bf1405005600a8205051e29c4094812d025e11f4438876f0ef6126438d8869053e21c44348a05102e282438288331416112c01b429f930e20c4504428f89e227fc3528a02802b005434e428d8d4a280a102c20509c620641608a08840b1e44504401593fe169c23385970992280c2f5401380261dbc4ff80010b52169c233800105b6165c3378a0280270a941468975002a000400989ff091613c4538828f08c20a7c50582050eae280a102c59d0b52169c2338204851f0a3c50242a38cde1bd43ab8782851f122c23a828f011a0cfa146c2a50002122c23a828d130e28244db8a0b03e2281444383610b010a3e43d82c114110a36046833f10f616e2141c86b068e033c06082fc84e3023c04a424581060a6c5018757051d01f6048807c848305a41c981ab07161e3c01b42378ba6280a111c219085d086e2088a0a840b17b42cc41df8f0a24943e441bd9576244a040c0810ffe077a0cdcc53140631bc30240719416256426d406780e2019c1a0418989660aba0c2c2290a4230743f686e082e727fc30a820482c3280c3ac821a82a7109428741419726047c282410b8e1215ba042cd1305b101ee50282f514ca0a8a006c00d04ba021403d410193fe115a07fca0d0d7e1bb207bc05506e214bc08740f3941a26dc25240f1941a13c42db40d18592261a063cb7f1726047c11c40c390e6050205bca030782073c3d340ad8452148460e87ed0a060e1c3708c4b0446317a037c55b04f1016e1e081cf0b3900de5048a0313760a3c1c581c304020f72007c5370d95001e01b800707320e141464007806e003c1978a031412003c4e280370d4e001c105887110c201542d383631112220c1b581c10e7e0b7c17087e104ee016c040806f0c461c942cb858909f61dec14d882f038614b4265808308c101be105836306d62714353805510e221842d485a7017e0ac414d881b1029016e50489c50d4e169c05f81c10e7e21c4301877b0b2e119c15887370bde0a6c3a8854301e2206c50c86fb1266170a007c03700de266405b8a09000e01bc34e80bf006e0d8c1b585a5140626ec44488830b4e16a42b8881d00aa11543598a0b03821cfc438805b04ee1964256846100c2003c39285970ef6180c04080ad0ff613aa007c5a500aa02fc505845505620e6c0078091023210fc20940b79406092c50440818bfa20040ef406f941a00dc50186a70e7e09dc310808080bf02440414037806e0a0a026c9370d2100de01b839906fa282c1c28459140500de504800705be0b8401b85a70b52017c14485a506c60dac50184590fc21afc34a815300aa02fc02d8455103a1ab42cb8467036615440268461029a20941dd839b0146098c06880c305e900de02f80070b4a0d8c1b5859b14061afc5bf85a90b4e02fc02d8a09103a15c44dd806f1416))))) (q (q (q (ReplayFast.packedGroup 6 0x280a079c9ff0e8a0674016802904da09242b181190976282407983e906a6282a22cc71d011a1f3c43d886086a7108c2f442af811a0d843e74249822e1f1a0cec19d07d228220cec193191627fc39f8c4b031a30040f184b318a6115c609874516fe0e342ca862f06e6031c68e819d1a5234c4290819b0fe2159c28e85451ac635b46c484a3076616f45038de30bde39045058df5060e15545048d79088a360c6cd8d9704921bcc6fe8e0f08be03f46f38da30371067650489ff0c5e281c506873d055e067445e88bf08b10676252849706a6067440485f481e70e641be80f28bdf3474694851d1a6235b42a28d890a9a08cc6cd8d9d0bdb11146bd8d828bd3189432145e3811a1b622f0c6331225154e2968c4b0335099e05e8266894f346c2a9442793fe08f40d58537082905ce4ff873f02e50f7e68e842686730ce41c142c794160f7c53783e28027130425380128147028c16345df91fe06aa2c9c11f0b26212c6348c01053917462e887b28b7b1d8c2de848c8b9708a42598c028b93115c41e87c48adb304c2b645c382021f122e0c83b0ad216f635b8d30888f1694223428790f20a1a2dcc4eb0cce13ba2dbc37d0779167e1e087611009166635f85de845308a43f687030a560e322cbc6a70de1165640985510b01164e60081028b233004285421f908e1a3410f4197831e065c3e645838b0627fa2c4c7f109850f4e502846107a606920dfc1bf10aa21440d54587871a1f122c2c88710bd160662f87c48863280c3ab84308af314e443c87ca8ae30a2435f872e8adf18b4397410382061fb4381852b107915b629d8c1d0e0612cc601883c8947149425142218a7608822b4cd4d0e1515166a68796891b35342a243b3876612322b3c3b31a6d0eae1d5848c8aa70eac69b422b990208aa2a8cc810f690c6e18d8c568a870c6c62c400b8636002a0f0c1e118ad14860f08c588a1307840054337866e1422285c3370a150a7619b8c54845308a414e444384521482081c103053901ce0398a048833154c20c43ff8886069a1eec6a707fd071e0e38a06830b1abc1ee4153830a054a2a0c6150ea61cf439c45138a262822247c48f14190d364ca834c81ff03fc50643f387e62832251c40b0946079a29ec92d122514ee08185208a5b280c62f8449084903fe45880fe8833072420c4415882a27fa272c021004600741ca89c5013d0fe643c859b10c10bce39f868a855b13944ff40118afa03a2006c01100190a262d385a905121d044ff427385e6281203ac10f06d601d206cc26301b20ab20f4c27304f221a20adc1e907f2038a0aac15502b613aa239c7cd0f960aa438343398a4611ca066c0cd0671145e445886887730f540a6892f0771144e2bc888b095d0e0e6b285230705143e3958860894302342fb4419834e173c20c401387e6004c1c784a08a071fa43a786b70a251406046809482d7282c4a5816a825704b4092812b0c5a119c15e4415882a131227fc39314110b462cd82d0869327fc0948125126e14cc1a444f5817e02f439744db917e22f43d144c98e1e280a261c48d1a260eaa259cc1308ae11da251c19b0fe11266492877d0f910fce1f98a71052d07b60f6850a886f18b427f42d985b20aaa09ec4371b1d02be504879b027902a605780a90e0d125650383170b09123e256837f0939123629d853d0d6e34d2179c05508aa0bca1c6c2290a05042e3fc87f702160e342b7448b8b36221c374447d8c5a0dca23bcc1d0fd911d63f881cf191511b63ab859e88bb01b413180c9067908960a6822488b3119c10444438f121de433a442598da320a190c85506410d3625f86dd067d02c650282b9016108b63a2822c863f10944ff422d8c4208b2140c04905e900de01b81a680cb363c1a68d9080bb01740328280806700cc0d440a181420c7a21dca051a52174429f443780de36421fdc92d07f5109629c84b888370e544dd849c8833172c33740f381e6282a20aca990985104e6b686010fd10af63ab82bc82b313ec0ac8430881f053416543bf86fe0fb41df4407835a186a1e1c9ff0d8e0f0a202c8b30d590ffe39f87a10c510fee31081bc87df0f5c2c343dd940617ac3ab83cf8bb60c121e4c9530a810f0e4ff8619047a17a21dac46900060aaa1d1c88710210c361ca89bb06190e5e4a9839687430234088439787ae16520e3c2a7038e0cf21c3c1b9070720e46cc436f811a07dc1ff84b109450d8e30f859286af283441f83f28697070c218434993fe165c25c4347839209020f6c22903d90cde34f89fe86671afc314432f90462832196c61d14050c6e0f08c0103c5054e0a980ac81cf039c5034185882a061204bc415012d042e0d0810a801b07540064037914600da188c3970cb10c3e3ad8a0c861b28341a5849486131e64501430594060d2427d430392720c4217ec383140d096e1b5825a85f31c4c2b642ab8556363a17bc21901c90bae1248d971b3211146b2851885b306dc23442d792a61cea164cd790cf907c60f88a04855f1d7c18642ab9b2207e42f0417d847a13120bdc17b02fa1f32151c21909710a7e08b8560851b0a941dd41bd837a24520c1c1831419092e45386de83b308240ec4245941a060e1258ab90d69014e0d2818300a606ba120c621076908162328d9c83db304c4ff8c0108ae1f920e2c62113fd045613284b1039e) (ReplayFast.packedGroup 6 0x1be39f86a703260fe44968621041a0934036c621125a12ac39f81a9036e13fc29b847302a20f52023c95100dd009602a8a070112045c193806306ea0d3a00fc73f14061a9c0c985f507f21884503801f004a022414f8117064e094c02340258e7e28343108a0b125a17d402a8a030d4e064c48a837f004a0dac1cd82b102320a6c04f83950b3100960ae873f141a1884505892d089a17d402a8a030d4e00640c9837f140e12ac100806d06d60e6c08c802480db24b4310891302f2080439f8a0d141611341fc837f140e12ac42f886908ce06cc2e7806d05ba02a406d415d8e7e28343108a0b125a11342fa8a030d4e064c50483f906fe281c2558869041a057419382dd049a0154505809f079606a41ca8157095e0f8c14d82e9056109360018119072603ac110c21902d905760468a0681b7036c1e5857f0351036e151837680db0234503401f8e7e280c35381930bea0fe45058621140e28342558357003e022414f8117064e0934023401f88be28242fa80191af2344c1fc8da31416281c50684ab06ae34a462f8b930a76280c22485090e7e1a9c5bf83071bea047c70b8d651bc6040411085210aa611d429884c306aa007c0468a06803f0c9c00f84a918021532023c06305661cda012ca0b07960bd41f18157035201b406d401f8372346c2a58d31021215542e08227096e105c707867f03ae17ec2948d911b06216420940199412221c50383610bea188449689150fce0d8c3f187dd14120f2439f8a030d4e064c4898a0b089a0fe4506837f140e12ac01282ed06b60d44023839509ca007c3c682970e6e098c3b0839b069e0da4177804b01320f9c35c801902ba13dc0d284f304d6197a023ca0714161f8c50488870e7e1a9c0c98621125a11341bf84ab008d0d465038a0b141a12ac3ee873f0d4e064c4968a0907f200943f188870c4211341bf84fd008f01545058a07041a12bc14d804705620f2c17783e302ae0d42176ca09110e1cfc50186a7032601543108a0b06fe0bb41cd82b102320a6c04f8395095d17d650282b480eb10a425b40478232011c03a837586ea1d8439b40258112045c012847286a306a41a880da8be715642f183071be5177e6f385de8abf307438145578abe383211dc23b0aad17be11d8dfe8bc71bcc2ab45df8de637fa2eccd891b39152e6c3854a8a53361c6ce45098a1214a2005c00b0a51102e284840a8b87002c20545258a4a102a28dce410a35147e720851e87a339041e845c19c86146a2dece430a3d12de72183d0878b12dc506421f9086087a16bc61905ad068e2f18a068343068c0d088070e120e7c1e24337853a0cda1b1c5a906c50a76114829c8b73040404b40758232011c03a409f9416116c04f422184421fb21c1c3550a9105c634b8382828f0ab40a381708b3319ac218438394061a9c1c145858b4a1d642ce451790e2145a22fc9ff0e7e17641a48621055a198432d83ef0d62117a2a6c7d70b3611b228ec5c30a210ec645483b0826712b4312402398ee132463a4021804600842e84131826204cc2a74139827204ec2a74507802e006c2e844c189c224042ef44a98fa61a3c0e78c8a892f280c35385730e0216e222fc5a70b15113e721844e8793169c2c243978a0635b21c1c5fd06090abe5018449109508de6b2883a84231fa42a242078c4224b448a4205817e02f4398409f8f1a027a101c6ff005906e668d81b883f31f4c40941b98ace17020c9c0bd017e18320c6c87b10d10596316839681e72244254400993fe282400481ad105a0e243a0402d8d3215a2014c4570fa6080a004c0f31aca064c6458c0103c627fc0c684b30a42115c609823716fe0e343e986ab0fe2002c205823504060ecc1aa8029140e00247218a0b060e37d46f1802d0c5e368c5048d7902ca1694445885e82cb07a468e81f90ace10cc41d8d870a9a04242aa8a0b1af2390c1838df51bc606e450481650eae280a0b2cd911b1e214c4ff8859047a221c1e4820708d2059415782ac8373366c0eb86f31bfa383c22f80fd1bce06e46cb8d83106e35b20fccd1d1aca282c1838df51bc6281469486ff0a3a34c46b685691b1208146c1854d0466075c2aa86f31bfa383c22f80fd1bce06e41c18d971b1e36440fc88590c022102101c4571916141c34740f3941211140c98c8b18020634609823716fe0e344ff8a030ba6312c22b81e309661f4c2ca85210d561fc40798009092e130469486ff1416002c205823507660e142568c5f10e2390c1838df51bc635e46d18517172607a408f8d1d0a3a16f469885470a8a04246c385551b36075c21186f30c4a37f4707845f01fa344c6f381b91b2e360c6b787550406084426c45079896165219cc3390371130640e8a08892f282440e8a0488b314dc2f94237832618bc4ff82d1140500260c989ff00121d142cc8a028013002450441e993fe115c6458c01046e031a004c9ff032603cc01680290c5e280c28386a50ba607a404684591416112c256826d04920e1404685630cbe1f3c147811d02360d7c2f4843d033a027c31b8079001111663e78353140907a639e87470b4e06b450381c90c9e156c3b98951131607a21a9c88706c1067626384c1142d03ce4ff8193141a03cc3528a02801f27fc49b846b047a003c0d540f393fe00b401480f30e3a1164503887110c103ce0798a09048a)) (q (ReplayFast.packedGroup 6 0x106c1958331070e099412782cc82e328140b884170eaa104c1758074827328342558a0318be06e42fd81d700ea113c3dd839f06ea153a044ca0d09e2282c00c8a0913fe24b41fb81211af212ac6f18a0308920fe45bf8c1318020e340bd8c5f08ae1ec43438b93023e143440f8d13001603f42a98531055e0eac0ba846906fe1a9c05e8da3102235940dc863b0bf604240eb8075089e0e7c20d838704ca21a41e1857b0caa195c0ca808880df0ad45028d290c72117c09c84d90a9e176c037412194061d5c35389ff0b16169c2d4862d0b060fbc0908653079d15fe443887110d10e4e5c9856d182605041c986730f61116650684b1039e0d5a19dc537067508fe41e823f07190a1e0bd82870ad90fde22c89fe82e305d469e8d3f07ee13642a7880707e205c41c3428796fe0a1c5c945738432158a2b3c6eb0bda176228ec5450a3915463dd85450a21153608085468327064c6f1454b81fa170a2a1c5430b8503f607e85428a93052412e454783f216042a845458042141c27c45039af20baa201c5fb069e111428142eb88060d3c6c182ea8a5b17ec0bb451b9a4e28143e1851a8a53110c012852118020a72291c55503ae148a0bbc10903ae05da291c67f08ca00f4257c4b70439117e1088453003e04246b28555088a12ba227c3df072d10b62168613089d05de33f85e308be00f40bb451f85e20f7c1cb8d828a3710cc108401f84221eec279834f003d140e6b287ba80a30f5c02844f79c1610a2279cd79089d13960fc821680a307f402844dd88860094290840b053a14c43f883ab06aa06e42dc401f8212075c00f44af8bf611940eb84af0439007e33f85e301b600f400f44af8cfe00f425b41a1826204e40d044a99c22147a24bce110b790c0670883008853384421440db9c1e16f201ece0f01b500ee01e803a891b37a46fc44799a3a159a232ce170b81117e70b851a88a71d8c2a5444f891a152a1aac3550a9511363b18546887712342a3442d891a152214ec29d0d5510663e986aa882f140c2a244138a0635ba201c7e91add100613682650e610a0e3658282879326244d58986830325440c043b989e208121d1c88710bd077622081dd0eb9014602881a6873f1f543514075941637d418385550cfe35e403a412182420f5c1ff40518bd601420d0cd3d1a7e0fdc0d0839f0c0e2862177c02105dd063e0c7860287270a746344389826211a21c3ca030ae61c041844379915617821bac41b0b7d0da637187ff0f0d0d462918386869f11942ec4325899218c217acc010f26040211ccc01020208e2177c50711020942176ca03034e07f42f5830485d3082c5044231989630041148c530462312c2ca810085cb1d7426a42d38d7e10b2159cc7518ee1104371871503b90ac604784008547166c3f942978712114a141c3b90559095e28883de84a720ec01680210a0e13e4315420d98260832126c62d1242250448a421f843e0de2113c10109a9085e2c0822a841b27fc60084570b0d081630a82d083e737a42f741b3924e0b4a0c9c30704ad05ee22185ca82f32e4c08f833682ef0f4410e415d80221f2a082c155035503f6600822881b7385c20b4089832e05ec26e40759c1e360c2de82f1044e379c03a401993fe022400c8a09000e281444385e48113282400c879501b600644ff873f0112045c50186a7032618841cd836b1021036e00c8a0507462822044c9ff07f602244ff86210e7e280c35382051416006410b805510220dac1cd82b102320a6c04f839514061a9c4ff8621125a24542cc40899412006440e8a04803300644ff407581fa01d2037c3050b7e0fc434b4019803224b45048a031376125c39f8175066616a42d3806d883207241e1878905c9007e25b821c8033283400c82771406174a00cc0190b4a2824445885e80330fec00f873f14061a9c0c98a070c4224b41fc8241003206d4044811707360dac305885f01d6086425c816d07aa173c233817902ee08343e6819708050066310892d122a007c02a8a0b0e7e280c3538193141a0dfc00c860b07360ac408c829b013e0e542cc4019972614ec50483f9004a1484296892d18be280c224850908be1cfc3538193140e00646bc8a0b060e37d43108e171b4635946f182b51a52344c298806f0036141c08c843b06aa01b42a381090aaa170410e84b7082e383c33f81d70bf620ec33187f10516322a037cb930a7628241fc8b7f004a14842968c5f140611242848a0708be2834505837f0032007c15a8d130a6234a46bc83071bea385c6d18d651bc6027c1ca84790b260eac331835500de0c8c6c785470212113c41d8601092d01be22f8a0b1406281c39f8a0d095618841bf86a703260f2c037808d140d01be08283bb03e6093a036c0030e7e363c23483250baa0a8c075401f940a0ad200cc6210bea1cfc50186a70326006400f81170c160e6a00fc0190e7e18842fa8a030d4e064c00f81190c160e6a00fc621125a24542fa8a030e7e283450586a70032064c1bf860b003d00966008102803f027c1ca805505620a6c2cc40198e7e28343108a0b125a11342fa805514061a9c00c8a070956064c012801f05060d6c489837f141201b40468a0680db0c9c03680550c42282c496844d07f21cfc100817904b6217c23381b30b9e036a036c06f06d60e6c15881190536027c1ca806d0715) (q (ReplayFast.packedGroup 6 0x261c1e4898f124e05f40c685ab07ca1c8415640738d7e1d5c30a820f070e1cdc08880770aca1cf405f8467115a261c0398a030d7e22b41e480bf14160e3c046888710ba09e450281bb12621d343be820110661f2414c8219049e070c2b180ef06be0d342934073831a03a40398a07011a280c1078127031a02fc17b86bf08ce169c30a8757029a22b4501812707ee24dc03785d707fe17740d5407386de124c065826300c201ca0bec14d04ca023417b828b04c600140be41998d7e1d5c144859c82c3229c50186bf132a0fdc4c34159812a09620a2c0c10679034e06986da82231afc047c7570e5d012650489ff0aba09dc1c7881d140a112c0e7800b095a21c450183f70a1e1a7439085a70b521c9c30a804905521e043bd81a705da17ac0ac823d05060ab429b82428093280c1fb887110d20dac40e8a050d3a1c9c05e8603011e000c00b801b003a0464024811102c20a14100825e811f280c1fb869d0e420c0c438850f0b4e21a42d48727095a002c13281cf011e280c0058265039e04bc2f582ed0532051417c882f03fe07ec158408f811e04540fd814d0f3a073415682910b5608f417c898b033206fa047c69d08ce21c443488890e420c0c2d385a9001609940e7821f011e15ac1bd8973105619d210fc1f7029a0ab434285ab1316087a12fc26f04bd0c7e4ff8745063d0b6e16d8a0c87e3099403b415393fe115c6098c010b4a166c5c98b7f023e054a1f1c7550a8a1e4a063c9ff08ae304c6008511018e1d742d7853487bb18e40fa437d9896322c68987550a8a0bd462f434d82360672192c6bf07ee10c2184c219081d0aee13280e085732e4c012408b802e1db40458578843f087c503428d9322262c13c881081971454065834c8503032c0d142718582134c00841f5989607d212cc343006201a436642558372095441d41058f0a249450485bb0fa209bc325810509ad09562a2881e848f282c1bf800b07960f8c15b82470352052c340424383a2076a0fac7bb0a3a05da0e8c3251405073650185e7099213ea0b0c61514061afc0b081690c9a19220afca070c021744424815f09ae12fc1384171982630040f189ff08ae11dc2e3881f02e21e545c941b383f20e7a0d6c395138a26ec2478a0a828720cc2744111940a022c14081a881e725744e180f2813b22844a581b2812712ec1cc81c9051a101a03cc12b039101de13683dc80c30b3435f875705860fdc25d8077073222c445388bd117e282c0308467011a052c25082a5079e07d430d8243035a28242fc830880ef1afc3ab82c3011a18b41fb86bf09761d5c04a80a300ee12940888571013901de03c807703e9014e00c805301260e4422d81431415024e02a801900a627fc04941439162133c4ff409d8922120c31b40938c421afc00c84bb011a1d5c1618095012614f445888bd117e282c23381570b3e1cbc12c81ae80a71afc0468053096209dc4ff84010512282c0ab838f013a09b43d3409d8146095431b4053811a1afc1fb81d100a607440e6805513fe0dc4297848705360aea029c053097e126a029ca0b02ae115435f814b13fe0df41f883e30eae11b415c859d013a1c8c0a1809300a5100635f87570b3907461fb86bf0b4e16a40e484a4838b071420041cd803202340e684bb116227fc35f87590b4a027404a81d10b090956238848301290736505815708b61afc1fb851304020fc416383e30732129204ec26d04ca1cd2029c255039a014a049c09301390b0e13282c287ef26ec5044043806a010c2b143ef8c361dac0d2406d8206304c22b806c87bb1e9c4ff42c384da0b0c4ff43cf8eae15ba04ec09d03e903be08e835d01dd0f0e4a2893109810e7e6258101042d0e5e625853b03c215b40cd8c1313fe300422b883d09c90dd611485c70f62312c1ba838c871314242058449189607821c3c7470f4d021e043811701d1025e08f8b930462025c1bac01918250cee39b859d04da1bf2198c00b0b2d0bae1c2832e81b719fc06d42cd8016280c2e989fe844f1f0c11342af84061adc41d42279a26105a0c2c699087505c6609817081b7036c31a81848383036c0c2c4f7030904865058df5060e04820cac63b0a59061625b821c82ff0f7c23181e882ef344c22741758bba05fa0b9c5fb0712100a044c83b011105c64ff8c010b9104e63a087a10fe5048631a80db09ee12ba073cda30a7e080c1aa85fb0212148a040c397044d002e0058a0710e221a44308a09111227fc0ba85a70b52280c3ab8a0710e2070449680e70f021dec23382ed030a02042e240e7829e039a036c83d0a8d002e504800b02e6280c35989bb0eae16fc4ff873f08da16a42d389ff125a01b2044c4f30f760d3c0bb406f867627fa005c00b140627fc1ee87408017344c00c8c131406112462f800b14120fe45bf80fd02f6154c2988df514161d5c3538175141a368c4ff8c0108ae1a1c496837f071a1ec45c983f7055e047c1d5850d103e129c0908de3060e35e40378a0b003228244ff892d07ee04846bc8a0d0956378c1fc8b7f02f6304c07e855308ae30041c68c5f0f620abc6898a0308921a1c5c9811f0a1a207c253800b0a620eac0ba84690eae1a9c2c585a70b520dfc39f8181017a368c2788089110e217469486390876042409c8d65038205c450684f1003227fc22b8c011406317c609839f0426) (ReplayFast.packedGroup 6 0xcc25d808d0c421cbc11684f505ee00c4029829f0bd20f2c49789150cba13140a6809303ed00ee09285a301ea088a019c9ff0c42026a015cb93023e02b200bc0f9140a015450480171802078c4ff815d1896078420586211b4603e46948a051406317c15082bb0306194407f8de3097e282c6fa830700661a74496861707f2217c4308a071aca2e4c3eb8b7f06d615d4030811f00d210bc19b850b0a52058424382350986012c689866304aa00ec01580a9030e03da01dca0508b60e040458d7905560652019c87b10c1005e00b82a11405005e50483e9141627fc0ae80f9140a001c50384bb038a005c04684550c2e0fe442f81d910c20f941b58069085e121c14d8a0300c200ec0258033038605d2019c099014202ac18c81af05ba00ca025ca07011a02e402b804b01a500ee50282df0161005e00b89ff01f228140038a07011a1884504844703b20fe4430885f07ca0dac08b8069021e043405c80bb00c6280c15d84bb085e0ff419e803b054a0c7418c40f984122822071c62113fd022624680e30112064c2ab842881d302f40be408b8036022a069c159067d012605d80488017099400583a0811303e406984a880bb09b42da80e8803f0e54275400d8112003400f405183de014200cc01900b9061e00583ee82b700640ad417594060c94506416b801a1162078c00d01e101ae005806a82d3073c006821282c300641cf415d80160bcc5064115801604520abc00b0ba5049e1c48a028243312c0d941118336128c2c4406d980201b2067c67f007b1554067803d01f303e410e40fd8026036a07cc3d1001a12da016c00d005901860308a0c81b7003406d40f782222832049c093141903be1fb8a0c81cf003409040e3801a070206ec00d01cd034e0068496819f00342324075801a01d2066c24b1419032e00683c4818f136c50640c1801a0fca04ec00d091d026e3688a0c812300341ab4083801a0cba03fc333141901e6006830e80ef0034268406986e22832029c5a114190116006836c8087003424e4039917a283201ac8bf141900b61758a0c8027004c50440298976061a009cd79088a1eda006c2cd001a00a4503808d095a00b40d881d5062e27fc310853d125a0d1c4bd85a907ca071424a83270026025415480690352103405c8030805b003401685a70b520d1c4ff402d805a0f040e78a03079d00b6166800d0052281c04684ad13fe0fec310853d040e092c1cc897b117a22fc1c8846707ca07140fb86d3012a053414a802d140e02342178a0b095a06943b28039010e17a40d483cb075e004c362848101820f9a016ca0701360a940d14029801a1a742d385a9039209044ff40159416116c69e85070ba20b8c1e58157058d00360168029001a281c00389fe801b00a413b8a0313fe0664014800d0622282a009c281068500364ff8a09005a00a40468a0300a612c435f827700aa11541fb80070b0a0054170882705be118412e8765001a1d2c03f829b0026280c3a5800d0d7e023430580f901d20fc2009c07904c606a408780f700061d8413e82891416004c0228043006a0c2c13580dc808b020c443885d00f608041c582d50c96063a00ac02d00ee14bc1448a0b002a026c1ad4015940600a4016800700ee14bc49686210b3602fc1b58015022e1afc0c6856107e10056014802d0a5e0a24505838f017e0dac0468a0300a612c40228029005a14bc05f836b141202345018053096211541fb8317001a0a6c07c84b5002a0234258860b0006166c05f834301d20ddc27f826d044100560d482dd0029011605581a5008a06340d48869056e0b7424080d30751020e50183f702e901e616e82c110da0d0406780c100f501de014802d1406014c22a8055141212c4046800700e6098c35f82770b0a01dc310836500f202fc088407981ee0e6c144826d1416004416080b080ef00a40168a0300a6115402a8a0909620234003807304c61afc13b85850eca03dc08780e30b361d84310873700f209b4055801101220b0403b81a880f300a40168a030d7e09dc2c2876500a6115402a8a0909620234003807304c603dc1448a0b021e1d841fb80e3053605a42cd892d00f21d9402a81b50cee024404681a5033e0864161815c80f30b0c0d4827100ef010c1a2407384ea21d41a9833d019e030417f404984c606a401c80ea805b00b45028a09110e217a016ca05141216b42d381c913fe0b5a014ca0307ee1afc0148a09001627fc107862d04ca02f40e7875702d6012450383a1022a07ec0a681cd0f3a24b4213817d000a21ec1318573031500a64ff80771bea01cc6f18a030c5a044435f8da3013a281c6458c130eae1e7c5bf80fd02f6154c3f880831a520b4c0a080290dfe35940168c5f1a2618e419881f5069e075c33f8a0b060e152c11a84c31af20d5408485551b06115c62587c5023e2e4c2b287370e7a0e1c13680bf141201e40c0892d0ab604f4178863509ee382c180821d019a1eac28c80cb0232031c1be40cb811a2dfc2b1801104321f2c0c582b305e90276501862d0d7e1d5c50485650e6e1cf41fb8079130e156c146408394061afc3ab862d022215942d3808280ef280c3ab86bf051215ba039c9ff141205845038a03024e0fdc166808d013a01cc0b08a07059a04540a681cf09620234132809500d6280c1fb80bd0c2a1afc107879d114e)))) (q (q (ReplayFast.packedGroup 6 0x1c6098d291896317c4388d1303960a8c5c98b7f023e14ec2b6839303da049c0f0819b045614c41d586631802055c22b802b1af224b4505801906fe0c1c6f18df518be368c222881d0fe60a8c5028d29017e001c0c281090aaa02844ff8157103a007c5058d79060e378c6fa8c0103c6312c0f0840b1a26281400384b3033614c462f85c7182634a422b88711b4611143a28b7f041a08ac1d5866303961fcc5c9802b0e4205fc08f818500ae0424113837d0aaa17ec20980988143115c015811f1896344c04d826501e204541848668813718e45c98d791b46322c02b82270bf6075c06d801307c6104a04cc1d701f9025e2a284d4812721c43c28937106a085401b40358b360fc4072401f93fe007c01a80191415023e25885008097086429c8248803f003400f84051411007e00f804a81171114410406983720e0a029ca091af2014a025c13f037a24b44ff403d88820da4204402586aa184c1c1401f801a169c3f9401d8096280a00cc00d00321fcc2d385a907ae09044ff40199412024c4ff8025003a0fec006808f059a01a41fc87950fe62dfc5c9811f007a02fc22d84ad06fe09940e7872b0e4e099c313801902320a6c04f801f072a0d2c123403d991608c2012c3fb125a003404782cd095a312c1bf806907f21e543f98621122a2dfc5c980bf08860784012819b08ea1fc464582650e56099c313801902320a6c04f83950b310076689809313fe022c69486630c7228241fd8df5011e378c00684451af20b346258da3060e30040f181e10a4a025c295806907f21e545bf87d70452106429883ab003a0614084803d0cfe075c2fd85690422358c010809904ce002c13140999916147462f40979b46344c331800d141211146bc82cd1896078c0f08525047e157c0cd8531075606140848639003a00f433f81d70bf608442a2810107f21e545bf811f1726312c26a8c5e8127378c00688711a2628242228d79059a312c6d1830718260a1c2a1831b033614c42bf849f10c234a45c9811f07f218b42d385a916fe0a5c2828df513fe115c09083ab0cc6024c1668c4b02a5024e31c801d030a042401e867f03ae17ec10885451802135462f408f801a28142bf8a08811700342bf8a08803b0eac2538639082e10ec00e407f87d60672034c36b1021015e60981e880a711342298445046d00ee6b28d7906a900e66008229071a1532014cc750d9207940144035802e090200ec109006900364ff8c0103c60b3462581e10a4a00ec6f18d6508ae186415a85cd1a52368c03f83f916fe08a40cd800d0782073c23a837300a6322c62f82350986025c10186ff0072147402b8d130c71003660081e313fe0b3462581e1140e1734505892d00fe0fe45bf82290336368c30c891500d2198401d83071bea0ad469484571bc635945048d791406317c1ba808f13fe281c166892d00fe0fe46d18619122a01a433084bb011a0074006826d0e4605342378219011602fc01880d901d9003660081e313fe0b3462581e116fe08a40cd803b0b9a282c1838df5056a34a430c8457125a281c6f18d65097a053408a8c8b057e0032047c08f13fe281c166892d07f2280c5048619122a19ac338866109760234136872303f60534037846f05f20864182871d0115023e25e83d5029a14dc08a82d90eba322c15f884b0222128c31587d704061bfc01c851d01b9022e3f78860801b04443f887d7012e080c37f8d13001901fe4ff892d002e0fd2034c06913fe24b430c8915128225442e682b51b460fe41748b7f1802078c4ff82cd18960784259819b182637d45058d2908ae14946b28b93072e08d4261802b04061bfc01c81e900fe282201cc03b14160c1c6fa8de31a2600e203fc03b060e27fc30c8de31aca281c0058115029a35e41aa8109007a19fc0eb85fb1b1e36441da8857109e1a0c2d984bc80d327fc496801707e900ee01d80cd13fd018e26c83b5062500ee4ff8a030eae01fc3bb8a0713fe0b3403183f914061d5c03484b1011a249c31082bb007602540fb81fb05ee03a40a684150e260b2c504871f060a194c48a407f924e16a42d380c480d3281c1fc80bf017a280c01dc2cd096202344ff8621124e04ac3ab803f057603143bb87eb06f21c8c0948063029a10bc01d82190cba1052031c621124e21ec1d8837908ce2182030c88b10bd00366b286390072003428e8c5e80bb18b404740579aca282c6fa83070019014e23e867880971d5c17640399aca113c1ef834f09e6075c0254035899a00f200bc039006a119c00b404b8466033a023c81f02021f12019ca0504c61174053401787f2280c00b89ff0c4203e450280ef054201fc07b82bb017a282412283e90ca212940638a0b097e0e6443d844b010e1a742ba8a0700ba00c403085e908ba098c21082b70ded005e4ff86210a7a00e402582db00ae014c4ff80170072012c16d85410066041c6f1869d02ba312c60081e303c212cc0cd84571826102c6d180f91a521d143a38b7f071a048411a84c31aca1bfc1578a0b060e37d45048d79032a363c6c88207049a011a02bc6291405014e4ff815d0072012c16d801700a6300460989ff08ae1d145bf802b088e2822029c6291405012e02582a11405012e34e8a0707ca00e401a89ff011a0714025803b0cda081a025c9ff02ba071434e8a0707ca04940838a0b0732) (ReplayFast.packedGroup 6 0x1843a28039011a1b4c430857d0e0e034c152876480130b34006808d007212b418a831700ba122401386d3012a097406b885f001228141b584610eca013c02081a9085609d202ec0651406073c1e0805c80cb0c540308745001a0e14166808d007212b4369809500ee035c42f8a0506d61d94027886107ca0044131845d0152051403d4061895a00341c2806d059a023401c80610da612b40fb814d00c901b60b48a030c4200fa032c315011a00e4496862109720f943b2824e80c30f040e7860c807300e44ff826d016d01263d0858e8073099464582cd00ca2e4c08f8039046201845bf40398072349c689826519160b346258c0103c607840328b930206066c3f886630092021420582e7140a10cc29f89ff1bc6368c31c851b0826282440e85031aca00ec1e383510bbe17cc07380e3125a252448e87a100e501260248061059a27fc1368265057e047c5c98c8b004614446008c4b16fe142c62f406580721a4c5024061807228142458a08809328244ff826d0c2a00e45028887140601843ab82bb08ce03cc3c8886905f621bc43b87bf0f7a09fc1ea832100f900e61328c8b059a30040f18c4b03c2102c68982e7003e12b46f18da3007213b40248a0900ca359403687f10cc60eac053808304162e4c08f810318be171c129803b069e04240eb80af0b362dfc28582310c7201e405887550a22008c21c8d7900c502c64ff861504d209ac13682ef075a076c0a582ad0d061362029cc5f00a502be13289ff1406188407040538472014a053c0651aca01245018d13059a30044ff82651916029c31089fe814f0b4415d8b7f0b4a08a433c8c5f0137312c2a683dc810728241058c5f140601946d18d6506a2099464582cd1802078c62581e10816344c1738a0900da1fc41d580490cc6378c5c981030b8e094c01d834f0212075c07182bb00f101b61668c4b03c607840cd810304162e4a032ca031bc6368c1328c8b059a30040f189ff003e001c2598c4b03c2282408880491a2600e41058b9300da18e41cb84a718260ee40f48227085a04245bf86150576047c62f806513fe282409c801880cb358c055856703ae014c242806480f327fc6f180658bbe026402ac5f301cd014e6898c4b0eaa151417a4049941234a402480551be901260328d2900721adc501888704ca207450383611bc6368c64582cd1802078c62581e10816344c173848b16fe08a40cd87f1075601cc2d2811f172608c42538053021216a405f8d791aca28c425680790f2201f40e380490a16317a024c3070aaa344c25382af01c60c1c6898265003e0e144ff8c8b146209b46f1841d125a04cc13180a102da065c024822f04ad01e60fe83f080e7221c42f40659a520154505406194061aec1f8405593fe25243d787a10746282201cc0391416038c4ff8a0305760262024cda302e6029a021cc4b0422147420b403993fe00e409c801f070a281c04184ad008600e41e6804900aa007c1c28083140e0c5c18a84ad008600e41ed83d900f2112c04e839504d209ac21e86450dca0d9c030801f070a108c265406181960f4c3b2804f0e1a02ba02aca090b4a0182024c317070a0b1405a83850cf60b14004854880730b3462f826904d6099400f838500f2027412883070106322c60081e3189607842058d1305ce378c6d18df500920b341838d79141209946458c0103c6312c0f0801f13fe0b8402a8135007237d462f8d791412344c132801f059a30044ff8c8b1bc6312c6d18007088a207428b8c131a521fcc1518b9308ae00640f4815316fe0e5c6b18479013613743044039940e3594032825d0622304c259819b0fe20fe46f18da304ca322c1668c0103c6312c0f0840b1a260b9c1d5863b02122dfc01c81b90bf6082c0eb81e9089e01d202ac265003e0b7c1708df5059a317c1838d791412322c60081e3189607842058d1305ce0e144ff826904d612b46f18da30c8a0fb41df85b703d605241548c75019610945038d630fe2001c43884450a2e05c40dc83ab024617ec253802503ae08cc08f85e30165012605880490b36169406f8b7f17261f5c5d38179053a08c41cf83b3094e014c08485550166281c3328329087a0fac1de40499bea0b3462f826904d6099400f838500f2027412883070106322c60081e3189607842058d1305ce12b46f18da30162166c2d28b7f17261f5c0bc811f053a08c41cf83b3094e014c08485550166281c05c8265059a27fc310801f070a112c496826d0106027403c80b1017e28c42d2811d014212e40a683671bc6368c600859b16fe312c0f181e1023e2e4c14e87d702f20e7c645840b1a260b9c11883b304d209ac12884a700a6042462f850b1af228242568a071aca0c5403282af0bf6075c03a844f00ae1444188805502b610e40658073009102e618a8645077e19ec0a48009019502ce5bf82cd19162e4c1188a091a26007c60089ff1896001c222881d182634a422b809a816309944ff862101c2280a04ec4ed098e0272045c08b141102b60a583b7075902ae6258591046218e42a8817680b327fc5048a030eae04dc09d81b70bce1e2c324868304c625044a8805907c2044c100829b071613bc421884702de16cc0a340a98166032403d40a783ae018c06d406d80da27fa050c2190a7203aa04cc92d0f42107a00cca03141600640ab881d140a)) (q (ReplayFast.packedGroup 6 0x146948a051406026c00f844b071e12c42d4800d001224dc30a8a091af2000c0118d3f03421efc3dc801d0bae22a427184d9040202b200dca071ac61114003802501360064609834f0a0e04c402981d7073a035419c85550fea006a007c00f001100164ff80291802166c3eb8c5f059a312c5c981030b8e280c3ab8009126e1854504881d110e03cc0388a0710d2063443b886f000a00b40238c8b13fe18545018757141203cc443886910ee21bc002881d1aca10cc6008c5f0052047c5c982cd1896166c5bf850b1a261444227802a805b007c1c7859b14061d5c30a8a09039e13c408a800b0e5603a418685dc805735e40014005801227fc49b8c7518ee0cb422087870e2a042c3448945000a0f0c27088cd00dd00a61058a08804f322c6008b93020627fc22b82cd1896151c50182050fad003e41a8036801b28242d389ff0c2a007c501882d0eae15dc35e800d141616c423d800f071e13c402d8a03001224dc504811500160c340aa83e501d1003e3f98a06800b002449b82cf04f60f0a001c0230b3602fc00c8a07011a12c4501801f14120024505838f0006322c0e784f104ca0454005806b0e5a1cac390841b029a1e7400789ff000a24dc13183a50595000e6fa85a70b52002400181651a51008e21b80088007368c1668c4b0b362dfc22181e10b4a0ae40cd87f11a262e4c08f823103720d3c0eb840b0a620eac00c803b073a317c600850b1406368c1668c4b0b362dfc22181e10b4a0ae40cd87f11a262e4c08f823103720d3c0eb89ff0c2a169c2d48a09001206041eb80510ab604bc3be83ff004600244ff89370c2a31d463b832d0dc61c5400780030a6e1d1c0ee87cc804714443aa83390a321fd42ac80890f56363c6c8885710b2213c2d9800e8033344c00f8a09059a312c6d18445103a281469480191bea27fc600800703c6078420584b3033614c429f80230fe627fc00489370c2a166c2d3872b0e4211ac4388009009a0864504886904ca007c27880bd039e24dc3c2821514061d5c0d6802d0cd20f5c02881051066138a011cc8b0fe2198c41d834f004a075c1ce87f30b36169402b875506721fd42ac801b8592022200cc43700110036092812d0b4e0af2004c9ff07f22dfc22182cd18960784205801f001a344c0048d63140e378c6d18a09088a20745028d29000e18e4609817b08ae066c298801903f2085c1d581b900d2022c08481d70036004c22787bb0a8a300462f80231726047c26a401b8012281c6f185df0272015200cc0190281003600d800c8047082c504401b9412006644580091022281a006c009140e0b3400f800d140a001c609845707f22dfc600802a801b0024503881d141100260048a0902720062004ca090012166c16680bf001a0e140468039095a006c0ff81f7012a0534011802d0182034c273839510f60d74501802714161884496841d0d52098c07682190f921f2c0c5841509720aa40a8871d0e36019c1de829303a201fc01784fb09d602940b383a6804f002404c402380720b3404684ad0036025400486d304ba0a3c1558da31af2008c6c182f11bc6166c5bf84430b4a0ae4290840b1896066c60087d702f20e7c11a8d130756359431d8109023e2e4c0138a031bc6368c2cd8b7f0886169415c852108160b34625819b046a0eac6b28039011a12b404a82ab0c7604240fb814d03fe00341c284f104ee1cb4390872b0836054c14881b905f217ec20881d700e9009e6458231037217ec0eb85df0be6039c04c4023801216942cd82cd011a00e468986d304ba0a3c60084ad03ee053408f8b9316fe00346b28c4b0046322c08082770e5a1c845018c5f1826054c14882e5089d008e00485a50b360b3404680391a261b4c12e828f095a07dc0a6811f17262dfc6b282cd0462113c6008c4b18be142c2888023065a13e4002892d084d006e004859b16fe110c2d282b90a42102c1668c4b0336047c5c9800d070a359404680391bc6368c0e781d308ea322c62f81e7180208c4285801b0766122423f825d1af20a3c68981b9007604240138d7909120b3462f811f1896142c50181cf19160f0400683851aca023401c84ad1bc6368c0db84390296028c2c6851107760f7c227832302e6363c0eb8075138a1042013c2ab0bf6075c013844f0156144402b8d291a4e1b24024809e804f378c6d180750131006e004859b059a003405f8a0307820e140468039095a006c2be82dd002200c408e811b04c6052c051858d03120b14322843f087a13b402284fd033a086a00dc1cf191600242cd8b7f0886169415c852108160b34625819b08ea079c68983ab18be280c1e0811f172600341c28d65011a00e42568de31b461d5c60082310a1606e401d8109004e006c21c814b0146163428883bb058a0c1422782a9125e17c41a7814f03ae0b6420e8074804f073c004800d0c2a280c3ab80b70e8e0f042d385a9011a00e4256802700520a3c19d87e10432000400e892d013206042398a0b021607c2014cde31b46073c64580090b362dfc22185a50572148420582cd1896066c23a81e71a260eac6b2811f1726003411881b90076042462f8c010a160e141558d790bf6075c04c8a0b1bea0c1c01485550a22147c06d40278012166c05f808d00720aa4153826301da086449687c880130024501805b0ead002616684ad0012) (q (ReplayFast.packedGroup 5 0x7dc0a6831f0fae04841d58c5f023e2dfc2858d650b8e282442f88871a52198c12a803b011e281444188891b4635e4002885f110e281400f844b140e0234258836b017a13c40b58315062e0644130886107ca004407d8032800b322c013803f013618e439e8747069e0f9435081d7073a10bc10c82250bae04f43c384d900c6144411d87550a321eac0f98089086e37d2001ca0b0be2271400783630a660d2443084c50e7a1d1c19a85ab0cba1c540a184de800327fc014811f1726317c00489370c2a115c6008d13003e0b34625859b16fe00145028d290002322c13b87211826054c235863900060004645872104ca007c2788a0913fe003450185a9001e282c05f8009126e001c046811502d60534195824f0595001e504800905fa358c4ff89370002322c39080c30f0a21c40028d291a260b346258029003e09dc0a98639182609940e78a050b362dfc2d480bf023e2e4c62f8a03001a185460081df07ae06042dd804b0ab600f40af80810031000e5038d650016000c26c802a8007312c22780970f75000650489ff001a280c2d4800f1bea282c1668c4b1802078c0f080291726040c0cd84570b361f5c0908d13000a34a43318a05081614c41d58b7f023e317c00f80091b4608c431c8043003600a40028d29140a003400188111b460b344ff8c010b361f5c62f8d131896078c0f08b930206066c22b81210cc6047c5bf82310c72010c00f8007182608e40298413069e075c2058531075613cc1ce8a09140600240498df510e2112c1c784b10b5202fc49b861506d60d640268d79002608643fa83d700a21564044812f0002058c1ff820110621b8c0688021002a0b342588827086a027404880b10cd1005612d8059009e13643f080ac80070014502801f089627fc1668c4b1802078c0f080291726040c0cd84570b361f5c0908d131a52198c20585310756047c5bf82310c72317c02184f30b52280c0068a090012368c6b2809b069e075c1ce801d06d635e40018d830046141c0988df501aa0b642aa82f107ae01443fa80010efa138c04482010f5614640298c13062209cc1e9882700be005200ec18d059a00a4600859b0fae317c6898b93020600146948d65013600746b28005140a007c225838f059a023425885a9017e27fc501800d001221746bc8003004634f41eb80510efa138c24c82010432028401a845d078202b200ec869140628240c08877059a30044ff80291726040c2cd87d7000a34a45028d1318be280c6b2809b017e00741e080b707e21cf40438a030eae28246bc800308a218044d885dc803b21bc43b82cd13fe00a4600859b0fae317c6898b930206) (ReplayFast.packedGroup 2 0x5018003000e00140008016800f0004077400580021292001c2a1000300043f98a090002217c4448a030eae27fc166805b0c2a0aec0068009126e281c258808d03f607dc0a68003059a312c60081e303c2102c68989ff00522e4c081819b0a62115c30a8009126e280c00082bb140e12c43ab805b011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800800000000000000000200440100000601000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800800000000000000000200440100000601000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800800000000000000000200440100000601000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 54, 76, 86, 90, 101, 175, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800800000000000000000200440100000601000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)

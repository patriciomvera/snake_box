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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126450643c993fe14e44968644878b0ee41e080a307de06c21e1c9ff0a6e1a1c32643b783be1adc2e785c6876b05841ee43b1941a1adc1d6c99912fd0ea6504879710690e9641e8ab310750e7e30983348727264c49c89e486f71fac55887ee86f3023413280e886ef22e445d81ac86eb1fec3fa81b486e726dc50643719106222450c436d908a0db21b7c87310da2862176c2ed10460db642481b48693132c19bc09504450cd62f688bb0b8d0cb608b811903610ca64d3899909390c7e4db8a08863308ac527822685e31fb450242ed940e207c0c5882285d70c5c18a81aa85d30dac43242e59cfe3a3a124c24919ad0b8e1248cd485bb092466942db8492334216cc249199d051e0a38bf085af051c5f742d5828e2fb2169c14717d50b460a38be8842b08545f142cf842a2f82166c21517bd0b2e10a8bdc859308545ed421b84362f1a161c21b17890b0610d8bc2857f086c5e042b584362efa14ec00b176d0a6e12c8b64853309645b1429784b22d8214ac25916bd0a4e11f8b42849f093c599428f849e2cc2128c251164909761288b2284732c5412e8239160d0a3612e8b02851727e42ee428993fa15f2143c9f90ad50a164fd82c08507282c4db879b11c50a06443885e84ff1a0c2ea864a84ab33ac676824b8f3e2822124cccb0002333211dc055140908b6041807a843b22f445f81ac84372eec0ef8bbc842b2f5c5ec81678bea059c505414797ca078c5f3410397522e9c5228b7e81eb03d45c9400b80162e8c5c981470016095c12c8ba302062d545b28b770016096411f8ba302062e945c58b8d16fe2dcc5b1827f16a5051e5b48a4316d5040e5c98b4b14722d32005c281020609645b3825716b209545a4824f1672051c10d821d045a08ec10a800b1d1a3a2c564400b80162b5a10ac21515c908ee1248aee845b08ec57e421d845a2c3210dc21b1639051e1258b2a8207096412b823f049e09445bd8b7d16d22dac5b28b5516ae2d2c5a28b33164a040c11c821d160a2c1c5808af5028e2bca081cb1502062c3a140c25904ae08fc5c78b9116fe09cc5bb8b6516ae09fe5a18b3b146a2cf2139cb7f16d228fc5b5425d84ba2bc40dc8af284bb087457a425996b607845ae4257847e09545a3423f84ae096411f8239043a2c5c58c8b11160a2c1c5808af502822bca12cc251164d095e1278b3484ab0954128824b165109561278b3684a32c7c0018b20849f2cb40df8b2e8497086c11f8b1a843708b410d8b0a845b08ec1168afa8477092411d8aec849309241258e8b1d122b1a125c00b15a9092610a8ae2847f086c11c8b08843708b410d8af8845b08ec1168aea847708ec11f8e891d0e2b1211fc00b15a508ee10a8ae08473086c10e8af6843708b410d8ae8845b08b411c8e871d0a2b0a11cc00b15a108b610a8ade843b086c573821d045a3a0c7408abe845b002c566421d842a2b6a10dc21b043a3a147418ac0843b002c567421b95ba08564fd8ad8801727dc5654009801229e400541f3801229dc00541e9801229d400541e7801229cc00541e5801229ac00540078012297c0054005800a28a400341e3800a289c00341e1800a28940034003800a288c00340018002288400141df8002287c00141bf8002287400141b98002286c00141b593fa27e450a41b193f627dc50941ad93f227f450841ab93ee27ec50741a993ce002a0d3c9e3001506964ea800a8347274c005419d93a2002a0cdc9690015066644d800a832f226400541958f6a001a0c7c7b3000d062e3d78006830f1e9c00341838f4a001a0bfc771000505f63b7800282f71db400141798c1a001a0bbc609000d05d6302800682e7171400141718b86000a0b7c5bf000505b62c6800682d7162c00341698b12001a0b2c587000d058e2c2800682bb157c00341538aba001a0a7c55b000d051e29480028283149c001413f800e1494002413d800e148c002413b800e14740024139800e146c00241378006146400041358006145c000413180061454000412f8006144c000412b8006143c000412989c60022093c4e10011048e26f800882131374004410788d20022082c467001104061bd800881fb0ddc00440fb86e60022079c2dd000903be16d800481af0b6400240d385ae0012068c2d50009033e1698004819b0b4400240cb859e0012064c2cd00090316165800481870a7400040c18536000205ac299000102ce14b800081630a5400040af85260002056c28d001102ae1448008815305fc00240a782fa0012052c17b0009028e0bc8004814305dc002409f82ea001204ec1730009026e0b88004813305b400240798276000203bc139000101d609b800080e702d4002407181660012036c0b1000901ae057800480d302b4002406781560012032c0a90009018e053800480c30294002405f8146001202ec0750001016e036800480af01ac002405380d20012021c067000900fe0328004807b018c002403b80c2001201ac05f000900ce02d8004806300d4000402f80660002016c031000100ae0178000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xcd60ef833480a7077c1cf403580a600d408a463790c22a2c43444db89b6044a232c465140902de0f080b6893b12745064495892a283224fc49f14190f761ee8a0a800f001c3b546358c9a27fa19fc33f140d18a600087728c4b2394505461d91d6282a308c8e71415001600287b68c1f1fa4502450183e61402306c825140d182e41e8a088c1320fc50446079042281a144c09705110a7e000829e8c0b208c503437b86f62812301c7f1140918063f58a048bff077c0a1433d867a281a1a0c341140d0d0e1a18a06868f0d1c50345fd837e01ea01bc1b9006d0f9e1f38a0a87cb0f9450543e387c6282a0c0c1e3030101be001806e8b8f077c2e34291800e0a4217ac2f5140917ee32489fe8bf3190c4ff45f78c9627fa2fac64513fd17ce0f989e485fb0bf450242f385e628122f3c83b1411177641a8a088bb7260c50645d3801227aa2e6c97d141917164c28a0c8b872604506456592fe283224bc49714190e961d28a088a7706fc2b2450b8012142a1fac3f507f2285a160c9ff0c3224b432442978a7627fa128c2c104a22ec45d4811f174d09462e182970b8209445c28b6d052a156c2b0828f04ba15d41468aff14562c022e1c29716fe2e0c12885c196d202fc5b545bf838209d413045bb9942152c64f45b79b1e14446c845b18e622a7439a45af85be0b840d545ad984e1a2c6144545871206aa277c00909de142a1fbc05b00760fda296c1b90a8a14b22c7c94b122115d62ba8b1288cf119c729458d88ce394214bc297173915862b08b3e8ab7156c5a7458b9c5a38bc2c5845d141507fe0fd8a4903fd162e716894d1c5d162663a870518ed161e6c7884b1b21144e3b085130b7604322c2c87910c1160e6588761195d16066418c8518ea31dc6348a5d18c115f669e87fd1a7d15ee0728a3b01c515e63ae872e88af1694397444f8e7e1cc21f0c457140a256c2278a0a85f305841f2429d8452088c1f280630a790a664c9898d14310a4e117822884e714cc3e442598c3a18940d64257829a07f211fc3511096281a10dc2f91409085631986350359051e1f08a0a81eb06e429640f18c6218a40d640c79a7a0c3c69f400b8af215ec0a38215049e2f5410d82990526002c11f825704b22edc5d38bb916d209cc0788b69174e031c59d40f196862d5c07a8b69174e03c45a540f596ca2d4c5b18b79171603d45cf429385262dcc14e8103170d0a6614e810305322e2c5d0800b177115ee2af8bfe8af3300460842c38abe2ff2127c2c30af20a5c5d0824f05322e322bccbb5052e2e6c5c98bb31752291c5d34297849e2e245c3827304a308e45b7424f84720a4c5ba4239852e15e42bd824f04a215d411c457b8ac22d022bcc55b16a115d65878059162115c665e8007197d15ae67c800519f5159e6e085131b7d12be711892f1c49119e2338e4f095e3932233c4671419158e73781f31ce10a6e73b80091cf10a661498b790536156c12b8b5485270a642b185610525158e2ad8b528ac32cec0478b3c8abf2fcc31b8bf484ab28242af8ced19d6095415e8a0a8abf2814675879d19d915761be83c48ab72d2c04b8b4c8a6321e429887c883071f2c3e88537030606d2201ce050806381a2acc97d1419155e039806b03f115564898a9f1235126e24d8a0c8aa728344db88b112f9154645488ab0359153e32389fe8a9b013c17941c5838607140d5454b8e9227fa137ca1704de08bc11345498f3620fa25ac4b5046a07ea2a3c5b504da03a229fc1c500f514f61f783f103610e6e1ce839b035514d650282f9145e0bf2295c803101a06d2294ca0710462ab44124527903e281a292c4ab070a1282291c2310451148611182270136147e11981b08a3b099413687308a37381447a8e068a33249448941fd83f228c40fe44bd897a0aa446983ba80b301642a48a048a2f169c42f45158d3a1a6450c450d8e8a1432233ce4d1c9e119c4cd8a068a272234504451190b2214c0da450f917a244a286c6150b261d74399450991ee23e450c450790722822282c8b5116606b217bc2f71409140e6168c40846f31d411b8c7689ff1dec41244fd904e281a1ecc38507b10f7e3cd895907bd11fe1bf847e89f720fc541883c8813102450b44f78c3613ce2e885c689d3282c4db837711cd139671b81e71c71138e3cb88e289c3381470388fb11fa06d226fc279022913760da8781104d136e51b810e89b3357c6ba41e59b9607946e644d792a62472247ce59091d134e13b810e894b29a424e44a3870a125a24cca0508aa0bda230c4611cc5123e2308e60868b0d1450341e983d22862242c37f08e111fe255849e82eb27fc32381750c89118e4db846288f7281422582f888e3283426583d8868b0d0c530834488df191c236c6850d122862235ce0507e6381a234c9ff0cae198c32344679c9a12f472744658fe229fc3f744638f3620d2230ce5d03d2397a229c44b1415112636486c70359111e30c891c888b1fdc3fc8a18850b0a14125c24b141510c64ff8645152e190a110c3e304420f9a213c9ab136a286220fc3bd14c20efa1ecca0d038e0f621fdc83d14110fde0b0844d035d0f7e3f48a0487b7188439b42ed85da281a1ecc4ad09390f5e443886887ab1d7439943d3925a18644a9891487a3281417d8a6305ed0bee17d8a04879b1afc50643c993fe1d1431083c88797)) (q (ReplayFast.packedGroup 6 0x9723c5cd1b1a611a5e6138697185100f6074803d01c91e0e39a854e8b9708742e547778ed2132c2e147759416051c53183e48ee7379c6fc4771829a27fc29b868705810aae503878713ee0aaa3b7c92d13fd08f6043823d03fd1db66258c52839b22f40e6463b929e18ea293c92d122505ae27e816b0a4d07363bd86288397072c0e681aa8c03024c05b42f1940a180455782f08ed733641548cda8ed326dc2688a0a8ecf36cc36c8db48ecb33643c38cda8e330fb438c45e38bc61d6e2e485c68eab1e043e8818f09f904ce53e87ce825b2ea45d3812d026606c23a8c5c70359172e0d685cb0b8d1d2e6c38d9a80fb01f42fe45778aee06b215dc2bb053d1d065028a090f1a18240c7860282a717d40a985f68e6b248c4958a188e4b0b04546854e8e3f08fc0d8471987d6285a38bc92d0c32252c48a471598a631a2389c7b908c91376492878502bb1f240ae87d085db281c176836d0ad21372388c36d036a1e04306470f8962125a386c44308751c0e3a287028e17089452582268e1306b431380f48e0f22f410e821501e91c1639f87038c2a1ce2315c72f15321cd2313c62b0c4e06b230dc61f0c3606b2380c53301e90e664608a0d073222dc50546ff8c5a254c48846fd8c3613ca37dc8a3114a06b237cc77d0c511bde39f86210e71075e0eb81428deb06ac0e281428a8b1884493891c870f0e1c2a2447f88fe2832042ca070962021419f46f383ba076c0d546f1941a12b40e984968ddf0a9414f46e9872e0e540d546e5811a0cfa36dca0d132a229c2b246d986c2220450346cf94f60a5c43d887101ca1b360468a068d9722b445781ac8d8b22b43c886288d87281c43885268d83185439f8736872718ac2d4872e83e721dc0f9874d07251ae60768a3301cd1ade0af83dc8d6b022407446ad9bca37ea355cde51bed0b766ed8db705b9198e6c98da48c9b35a46c2464b9ad235fa324cd431aad095612a8d2c8c8f345c696456b9a2e34ca14ac2950ad515c62b8856a8c8b31ec647464398f63252320c4a918c918fe6278c648c7b313c63544f989f231022c1cc07183d0ad615a8c188aff301c60c45758aea19346ca45758ade192c6c0456f8ade19246b5456f85b2191c6ac42d9859a19146a242cd84aa160c697425584aa0a5416682d919c1095612a8d18852b158c14a8643194d158e2b08641192115862af863f18f9157e254863d18cd12a6254857518a112a627c8563188509be52b84a9094e09ba27cc2d10abe30ba168c2b505a2306a116c1bf00260bac11642b585920ad460444f783be22bc36384f689eb1d340f9887f1272268c4f244e5912e15ba26ac9e1139d12be4f0857e85631354158431389f20c4a163c4f9058d104627a841086b713d41ad42ad89ea0ab211cc2390cc50a3611c8b97051a15845d742c984720b242728b9888cf12bc23346558caa119a354ce011c291a967018e128d47380470946a19bc237c234fcde11bdd1a766d7853e8d3736346d046999b16368234acd8d1b3d1a4e6c58d9e8d23357c6bb468f9ac235da346cd391a9d1a0669d8d4e8cff34ec6a8467d85b6348a124cc9b049119e664e82488cef31cc643466b98e2321a334cc73191119966248c5a8017002c61c4663972e0b2211cc66304722dc2331cb6d17090a6e733829a85af399414d42cf9cce39aa161ce651cd5093e1278c22851f093c610400b849e002c6124251851e302a127c66305860b5c1678251049e2f4a331c28f181d195e1478c0c853739a414d44619cb61182233ce4908cd1636722858c895f388425746559c3e12ba2adce1d0ab5159e70d855a8a7f36f429f42e39b760b8a0f2cdb903ca159c6e241e583ca3742326cd7d0c97359c324cd550c8f3504322cd2b0b07095468a42db99ce0b6a16acce505a90b4e67182d28ad7337c166425585b2160c2b58cdd04aa33ba2b5c56b19f9160e6838d08849332b412442cb99560b2a15fcca9057d15c6652829485b3190c16c85711946160c65945718ae23302321cc8d0c8331e431fcc630c7b31342bacc3f0ac730ac2afcc1705a30ad460242c9975a0a3215ac5610abe0b441648bcd17560ad22afc55f17ed15865ca84e596da2e0212ecb0104b90b9657f825c85370b9414d85631ce90a6e14d8e7c85cb0b9427285631ce5139614d8e7a895f139471a84af1c5513962728e3e8ab7156c71984af1c51156e2728e3c8a7f14fc2b38dc88a7f07946ea42e385c6159c6e342e383ca374a16ec2dd0ace370a16ec1e51b9d0b6e16d82dd04aa33da16ec56b1a090b6e6838d1085ab0b5416d825519e90b6e2b58d0285ab341c68742d385a60b5412a8cf285ab15ac68042d39a0e3432166c2cd05a6095467842d38ad633fa166cd071a15092612482cd0b0632ea166c57119910b2e17182cb0b0632e2165c571198d0afe16e82bf0b0632da15fc57119890a5616d82950b0632d214ac57119850a3e14782d504a22f44166428f8abe2fea146c28d05a60b2c15f8bce851b157c5fc425d852a156c2b0828f04ba0a342ba436b86d6281444a8a0882b706fc04a853e8287077c0c2815b0285148e00087930ee5115e3ae845680f706fc05c809500f513ce0ef84f282ab05542914051809a013c0288a0512a619d231dc00913d50f7e1ef8a048c7326dc50589bd076909fe13f89fe873f28344cb88ad12fd) (q (ReplayFast.packedGroup 6 0xfec2d484490f2e18a43be87ef07710fee140886110be1ccc502887b10e20cfc06881b1065a0fea154ca090b6216a42d382a889d322b437c435b8f2e0d6a114c7f90e6e1afc112c229146e08921fdc0490a250aa60ef81ad02ce057c2278a0b09d20ddc408862911960aa41dc435186d618220a8c7f90d8105160a881450bfd04a60a285ff013607e203bc07713fd04062cd887910c101de1a8874900ee1cfc0a482c480ef0d442d481df0b4e06b42cd85a50b56188450487370ec21e6431087370ec20d442d481df0b4e06b42cd85ab1412208403c8077102e1fe41118129012e04040d68a09132e1b2c4088a0b07ba0af43b3410187720efc19980d1015206c413f8003007a1444056810107f60e941ad48218c421cdc4158075079e0ee4410482b8bfe07bc3fc47998f321b2c22786f88f3328240a481f903ee0ee41df8129015a0ccc06880a903620cb408080eb0066043c08a80fb012e1c6450589b707511d262d481df0b4e06b4504897b0d6e1be431487ef02920ee235bc7970f321adc505444f8f2e1e64505815f07b90d6e3cc83dc86a318841a886b3089d0d461a88749029207da1a8c8370b621afc30a87330ec225e4504807901561fe411181290462025c1a8882b1412217c1ad8887061628121a8c1b10196035c1a885e7110e14d241bc837029217fa080c36b110e281402482f702020c2c50b483b8d661cfc2d8483992961e8a41bc6210e62057c4bd8a0b12961e8a41ac92d12390b1613681f685270a5c218421f925a1f22083c08d09e2139c2768475090e1234245841b0832104c08381490bfd02ae35986bf052608bc05581fa820f01d408389ff02a2104403a8a09079e10f441083bb1046282400b83d7058a21a2083c1f903ee04a404d80ad020e166c2d585a5087a285c40180fb01fa0d2c07581b10066044c10f810e820f20ac083835b141115264438548906718541ea435b90be0dac4438a0505ee2074024835a9057285c504810101f60d2c0d8885f110e2814413c04905ed20963cb879907cd208e43d8871067d208639f86b300ea077c3f787eb141616c42d485a7103f06b41bb87970c51104603a81b11412034407983cf0775103e2cd85ab023203b21e7c075132e1acc40a89871142282c0af435b819606c21acc61b0e6d0b165028a090246007400d800306d6012417982f7079e0a141838a0b058a0d6c2088359081e23f4288481d940a086c51782fc87271d5c1c94815936e205240dc8a1136e261a40bc7570d81205650587ea9027043c030810a902326dc4c3480f8222136c04980490a79063e3e8815d031e06d2406ca0d0ed2170a404c32d07f2200a386c43d0e19201e43c8862900b07dc05081fa9007046c08e8a168f3b1d7438244a3941a12ac251436186c221a215ec79d057a2812400c11f05911ffe256878c8ff31d843ab82288feb12c419f47af911e169442f47ad89b6039c14ac87b06d621a212ac251183a30c46228c5318d231fc64982bf05a60a5412a8d1d0c9234c46a38d5b1ae635bc34a8d890cfa366c34f8dab0d460b8c2c5859908c237ac3d68dfd091e383c2b3858c87ab16941ea47678d961be234ec59b0b6119f63b3869c85bb1ebc3b382dc83cb1d9c0f246578ed6195a2b8c7650ae10b4e3b282d28ac31dac12e856119290b563b282d48ccb1d9433e428f8ed60a3a128c76b04a1093e3b5824e8adf09743b2876b0ade35fa166c76b0eca0974166429584ba1d943b5829484ab09743b5876504a919063b5825d0c81157e3b5825d0abd0b6612e876b0eca0b646ab42b584ba1dac15a45638ed609742b144f98ed6097427c42d18ed6097416842c98ed6097416441038ed6097408144a98ed609742548c6a8cab002c332458b8b161952233c58b08cd156e2c5855a8acf162c2b346a18f5e1a8234fc7af0d3d0b8e3b382e28a7f1d9c6d8853e8fe31ebc6ee45998f5e377a2cbc5970b3206b23f7c7870552281a3f6ca170e3210f41df47eb82be17fa3f4c1b10a7a0a9c1dd47698ed22822318c161045116462c8863101e906460c8819303551f9e11b8c828c0f1d7431687388c0b181c55486048fcb03440d847e393fe18d4547854e8fc3243c39847dd8ec21d5c0e383188fb331d41238c768fab252c50547cf940e023425d833c8f97283435f89bb0b9915ce2b985068b7b2ea42de8ba68f8b09743b582d10a0616b23dcc88710d51ede438886081cf039c51880ea8f6b34a46a687b39a62344c68d47b19a92344c32347ab88c2163424787ac87ff23d41ff8a0a80171dac60087ab00151ebe6eb83991bb11dae5e4814d1795162e2c58a051c5e254a3b2c7650ed6281a3d6ce6d05351eae128824e8e231c4450347a988960f72022c045007200da22fc45f089a24523cac35d06be285a3aac87b0c6d047e5d4811f174d168e1f883ef0a7a0cb401c86b88b3f167c2d181ac83171d5450341838f2a1f440c1818b0a0d1c964ff86870c321c923d3c9530c1d1e9650689bb0b851e8e49684468f4327fc49b85d90861172e152879e81e306b407885e10b951e7e15c829e8f2b063c0c38506826704cc3e84793860a06c23c6c4cb094109fe4ff86830baa09fc53e86348e8310f450b463b936a18ea146c6830369058e2ee87410c12058c0da42399bf2382a081c23902060a32172c2970a72039212ec2e5052e) (ReplayFast.packedGroup 6 0x34a42aa89150e9e13844a58b7f1bea099413685c10952322c2fb8c7f0b4e16a464b86830cb2324c2a882cb0e6e0afc6f182d502e60b4c68f81251a6a05fc0be867f0f6a1f440c78d5d0a561a3c69e825518c21b84371850688e71224239828d00ce021c429451b8a36282a447c8211056285a013c02713fd223619680e8908b21145048587140d22060888a2f0229017e02f806303f51fc66cb81e58fe2369c0f2487f8042006439987310ec22a9c290809290131d14417406b80d6202243ec8510e5d218e01080190a3e024c385485b90e22182269c05509a50a36035807303f5019e033806d03f5094e010801904ea1482071c6870519009e013886080c316b461a4027907e0524244847310f6021c0138621010e11e4239848904a620240308852804f07ec036887901c603a401382eb10e2281a429c0210032147c04980b690a31af435d81ac901301cc032880880c301b4030880983f6152c404484d82f206d2300c021003e006428f8600908b363c1ab8d9082432ea40908ba69083217c4438a08907f11cc24480210032147c0fe483d933e17ca41bc54b105f1ccc553873089c311ac2708a0a905734f41868d3e904334fc69e8309102b15f450248119a7a299c69f430d8ffa0c3450246638cc60b72407c6150eae1cda404c7330e621d8455382269003015408647ed8b52169c282479988ba112c496861912291e1e50583f102b21dd23a7c9ff0a721d3c2fa476781ae06c23a4cc6918fd080625d808d04011d065bf88008d9b0a0454383d68d6f21a4543885e8c030cb4300451f8462147a30ec0bd06f1185e1ee80cd07c9182e0d684490b4e1cba2aec4bb054e15721fac11b023a0fd419646058b4a14b22ffc43f0e8114be43888608a5b222c42f451386d6217a07ac6170a5e03d2204c6170a590af67028e0708061022125c2bd049513fe43886cc890f010c02b80e287fb02e405d81aa87bf16646f543c783ce0dc21a8c15f0ee90d3e505844d07b90a76505844d07c901e61fe88f5141500ce03c8149006627fa092c5a90b4e06b2019c97b12ee25cc01984f109ce13b423a848708fa12342458125053a169c41d429d81f61cfc0ef81ad06ee05fc505829d102e1b041e3876102be21742198222853b1cc431187ea824b07f430a8457024a169c42f85b106a202340478a070c0a14ec4178a08824b13fc2d585a907be0ddc3658a0b08a607dc1a783eb04d21d843ab815f10d217fc1b58a09046a106c21488870fda0efc14e8a05024a203a27fc5b106a202343db8a0688a7023404786c2889f042c51d810c8867025c2ee43eb90f621c41a140fb8b5203ea1e3c73f106616c436085ab0b521d841bb86cb141621a43f5836b083628241df888707e20fac404880f140901e6245847d0066077c1e385a90b4e06b4243847507be10cc502848d08a6282427f844f0f2e01e450587ea89ff122c23a803303be0f1c2d485a7035a0f7c314445383be06b42198a0500ea113c31443e187c2112c50589b70c39113e504835b0f2e114a219c6290f2228221efc5a903be169c0d687ef0ef60d1e503834714660d021e7c79714110f1e019847509160f1c04687b706960d0a1e3c7b7140d03ee097812b01f50e8e02a8498869721ec4304077941618745498610806700cc03b8a0710e22182141c04909b503ee39f861b0e6102ae3598999130d00ce03b8a0703be16a42d381ad00660ddc3bd86290f2e2822019c0ab09e201dc27384ed08ea121c23e848d141600cc20d815f07ca0e8c2ff4033941616a40ef85a7035a00cc365834b02bd00ce50585a50b3616ac50383c7011e00cc359899902be166c2d585a5006605242d481df0b4e06b450383b90f0e27fc36088170ec20a0c1118a090d6e03ea1e3c5a903be169c0d68a07050604a21a7c2c50e6e18544ff434b940e1dfc504835b0c5103ee27e809710ba182a019ca0b02920efc0fb80f3024614f41f883eb04d20cb450b80fb01fa039c01984da8507212c50440ab80ee16a40ef85a7035a2824503877b10e20f5c4258a0509fa112c4b980aa8253281c43884fe820f05240fb40ab8822282a03bc4f108ea121c23e848d011a041c03b8429015616a40ef85a7035a04a403a82830efa1d9c1fd8a0885070ee41df87ef078e282c1bb8432825316a40ef85a7035a17fc09485a50b56166c08c828313fe18541ef4283881e00f4019829509b504a64ff8283025202843598150850706c406880cb01e628240a383c10f2e1d9a055c0770852023427884e709da11d4243847d091a02ac14189ff10750a0e1a5801d00360f840b3807503ee07e42a585b112f6217c0af820913fe1854504873305060cb41e78512869705242ff40ab81560d2c41d89fe869704a40d88a09069e0d2c42f8887140a110c50b85b10a9607ec1174433941210463cb862887f71b143cb845314090f7e0f5854b04510f3e0248a04828b265c4c340ab8d6604a40d88a09069e0d2c1408a050886285c055822f00ea07e203bc107011a13c427384ed08ea121c23e848d091601dc219814486a31cfc0a482c48553221c1ef414593fe0aa450489ff028a077c39f81490bfe20cc40a8411079e000c1dc83330202046441d85ab0b52169c07581ad0066185413f844f0a220d4426d42a9829228240a285ff03f207dc2a582a912f61fac1048a0b0c2a)))) (q (q (ReplayFast.packedGroup 6 0x34c43d845958ed2132c2e2424398ea090c63b418182b206022c6c7970399142601c88ea800b1424002448f8b1a123a2bac5951116219a16ec88b0b5509766a988c911c217cc16e876504ba1dac2ba8da48d23238446487c48c93354c3244561919223842b046559aa61a4226ccd5309b115be6a988c911c217cc2b7464191922384320455f919223842af42b591920ad22b1c8c911c2158a27cc8c911c213e2168c8c905a1040e46481028a07238428144a991c22324254458191c21952005c8e10016312462e44618b021182247c581091d23d66a98d5a91e7238462348f191c23112477cd531ab923b63168925114e135a475c041006d127e506849f14b2125a16cc59b0e710b364708d5311920b34324881105b11eae2c084670f5523a649386211225190e32182be81a7034c19e48e7941a265c2a148e582920ffa3b3c925114e244a038c07100ae1d9a471c7851185204669388111a5116065048581141639544e38e568b0339542688e56874731bc2c0424787462812121c247048606c2470cc3b039230f23f3cc6118da1f9a1dec3c114920ef246fc51f03fd23761ef8dfc91af18b42c748d18c8a15c2466c8c91726047c16848cb8c5206b23a0c149028508ae28f822a85932324164874091932da405f8b6a909b3154634884c918f117469a48c58d5e1ac40d645bd829607e2164c2c9020616f45c948c3940e21c427e41d183a213ea460c1b1054e0f1245bc2bf18fe324a45ac8b50b990afe2f982be8ae317cc2b842cb8be60b2a33cc5f30cf109262f98248859b17cc16642d98be60b6245acaa50b8922b62688986875b0eb4506489d82960fc41df489b8b0e35ea3b6cc830b0216243b643ff897607da03cc07907fe06c212ac54104a9213611b8c7e82a7054c42685f6913321c443448978d4e205a063cd3d1a7e031c3c9481b932a206a406c8610d8e04923d4c6350f3b29f42fb47998e7a1d1c50c472188ee095a342c5a90501193e342868906e11806359879c8927282c249844b013a0f9a035c06b0b83021c30044938f52282a036c06d044d094e0498252869f282c0b0834e88ef08d41178a168187282418a8a07018621c41eb43dd81262202061c0c30b8227fa1dbc8710c6d0ca61368736843708c40ac822481e3281417e8a2f0435030e06180b5140a282c240847709260c5450380c1000221c43db886906d618b40788125117e1b1c3cc83dd07ce0bcc0b383ef00922032078c0c30926122c18a8a070f6e18b40008a0909020ca44388125117e225405589ab0b52169c35980f105da21a41db862d0e4227fc49685cf0c9d0ede1db89290e760dc21dbc8bf016a030c48e83fb07ba059c1db89fe8e771cec3a98736912b24844a0891c8c9f14dc343864e9127379c11c48759a7a14ac69f485d940a116c429c05505e51e663cc89fe907f17bc2e348019002282a406c5c70a3e095a400c45b076917ce650826d193d093e2f9824f0ffa3072127c24f18691ff66138c2914a6304a3eec6cb0ea11f660fb80ad03f10c163fe830514091f3652a81f48f6b1f3436787d08f1b21c443d83eb01a20cfa1daca0b09960ed2387c89f1296249448e45a1941a0bac387422d87fa08b21ecc3d9141916762ce85a10359051e009800f14161ba4265815f028d1e060d8851f01161dc6033828d00be02da3a7cd871bfa366c1d883de8e231dec3144703817e217a36fcd971b32161c6bd864a8dbb254c223417993fe1a0c2eb85f682ef05e40bb85f68d430bcc125c24b14111a7e04681f68d1f222c42f467d9296111a33bc7590e5d19a633b866918ea31dc6368c6114b919ee438886a8ceb09940e782608ca702fc398463b9a7a202c69f45998cfa166229fc53f0b310b4e29f869e857f0afc16945f3849e30da2ccc5990d410b6e2cc8dec85ab0b543b282db1a49178616a8d2088bb0b5468f42e39b5a0b8a1fdc3fb1416252a1fdc45d140a257a0bdc17b07f5172e08c83fd01d517064a588b10f4516ee265880c87030e042e542f99416132c17c422d801a08b21c8c2df072110262998408850f224431d408f811e0a1a2c1c6570b0516ae43a859510c9044604981108b2326dc2e2456d84ee20022a5c9bb0b85150e359856489f72834278849689c3265450644d58b361d5c35f8702895f13ec5044473936e282a1c8c3910f3d0ec66d582e2871b283445f83b0871708742e6428f91622832144c5430b210956343867a83e3268c2f941a98bc21d6a0c5c1d90f19061e13281fa83070e2c1c681aa80a3009c54580bf00a20dac010801f065a01840494173852e1f22030c111145a044a028c02715160dac010801f0b560cb426d80271516016441f814d08e627fc03084f10c2a152c1e1859b0b52169c0a481eb03e221740f084790912122c49685f70d0606d4028892d0c2a16a442e81e1121a1fb450581730c2a203c3ab88510cea05fc0be86dd0dbe063c2834173844a024c0b387dd0ce901463d1894b03521964329873700a20bac5048a0703161c443c082870fa215b40c384af09aa18a44288289030606744e641218cfa1a7a030c83f1a2616ec3ec84891876312c32a8c13051e11cc4ff8061188e315c33b85ad1802094460e8c31188a314c63785810cf219940138a8b172621744228121029a07846a984791caa368c2458e431c2e0f4c49686190ee2) (q (ReplayFast.packedGroup 6 0x21a41b586130fae15cc29540b3831a19d2040c081017e216a040c0b3086a275422a805501662824479887110d20dac4e789dd016212b41c283a50fde125c19d82ab055a0c7418d81bf01020174089832d03c6052c210892d02ba05ac139836d06922404162855111aa151433086210bed02ce059859b12c905ce2e386fd029a0efa059ca0902e6139c27884ad070a275402a87ef08aa23cc43889cd043e02cc197847909120aac15782ad05620b1c189831d06ca0c6c05c808100ba1c2c142836b0de10a1617984990226092c142811d02320cb41b181e30eb627142b9852b062210f4310889d126e0b5c41b87c6843f05cc4388a0911e6139c27684ad070a275402a83a50fde277c24c821f079624b44b287d1017e0c34261421f80aa115417980af10e21fbc0e981d507fa06ac0c68037052e087a4f0c245048206c24efc36b0de321c4434417390e228244ea805508aa05cc059832f11e6273415582ad063a0c6c02e86f106d621a2378c44f04f105ce1c28871141212b402a83a50fde115424b86f103aa23cc0b9887106d621a20b9c2f3015e0ff40d5892d031a05cc01b470b8e16137c08c851e922f09e44ec45ef9802274a186c055061a0c2448b429d8c5204920abc1570539145628a854e85af17bc16b49b9810e03b23e3c0e905ca0cb44dc87c68b3b21442ce4771810e1dc23ebc24b0fae0bca4eec1d303aa16ba4edc26d0e8a03924eac9d50b4a217a19dc33b065e125a4ecc4cb02c2088a318c4cb0c61275e39f88c50e6127564458a088e93314c3a4892293a7160c4af85ac874b0e1413b86210749272e1bb8410920f21c44a242ff85fe241a13bc4f1017a09da480c14b03fa02a41df46f585fe24021d2c27910e221a41b586f50f6e02fc4e5805508aa204c50488f3139e282425689bb0d7e071c1d28231029607f440b43a5817e015419683a509b62204400836b012e274612585dc85ff031406782fe8deb21c43db80bf1396015422a8279141223cc1ee89d101620b84434836b089e043c4e78095065a052c37a49d188aa272c02a82790f6e282447989cd038e169c2d480bf095a2744265876914160ddc05586530749274613c81c700aa055419684db06d626421eec11707b90e9605f832d0362136c440800306d6025c1d283a902491d6e3ad8a0a939f031406782f48eb7055c1f887748ca708c432943a590e228242d385a906ee26dc1d483a5101a0db42f2c5e50eb5273606280cf01e1272e2d289648ceb06140d54653829607f2263c4c1098e245a13bc18904ee19d2088c1170221097e12f86529393166c39842cb98fe0b2a4e0c399122126be22e89ae8e5b1cb448849bf96fe23324decd4b0ca925fe3c287c88faf1f5c3e847f3940a349c2be86488ec7031c0f08874847b031c11e888e859f22244e187630ba50a6e167829a857f16943f9418f8c8625fc15f416b82d6063c27e49818bc234d23a8c98110e901ee0ee807a8c4f189c3a846fb8df61be40d649b983c614aa4dac04f006d0b5e2d485a7024a1bec3bf841085870b0c16b49b39a2619224d8c1030afd26be69a89a99a9622924d3cd790c950b765c982dd16fd25a6258808d03f523ce443889891df312c629863d12d119e66c48d9a8c1b312c2af88d1046d0d2643888c315021832116c2790691004e009801504590b5633c82d48493092416a46658cf21992230c2490cc90b3e23082ce85871184161465591de1952478c8ef1ae522964778d70849f093c47942cb99320b2a322cc3311e1129e2538a0c8c27221c502836b00aa0bda300c5a50c011576010801d0ab906a630981a88bdf1aec45285ef0df90a2e0a6828a8ae319142b8499b8a0a266a48bc803122e285a141c1190505268e0ea808103ed2686040807a933f12b424b49439b3635e46c3429f85660a7a483c32d021d01fe048807e91ff250c702486d937e23fa426cc7f0c851fee436884c8ac335e46c142bf8ac20afa3f9c88b120d15063fd85410fe5266e48181ac9327140c31e46458c8208dc322499190e221a247acd4911e9260e3b087368a87283410e854291930e641bf8542910b18b4464486d92fe31fa33bc86d110a21a22cec59d0ced26060f180c692ff1624630496d92da15c2205c40b078125e616d8dfc92db24f4322496b9a62253a259c1250f6d0fb625983ed077525a611b8c7e92cf123423a81f692cb21c44304963925e0ef24b0cc97059501e670280791c0d257e61888f092b7245455b891092ab11dc0fd494f9a8e23d24a6c0bf0f6d251e0e981d5035525161b5886892871034703493f8a06315249ec5030c7d24ee68e8d309273360c49acd4711ea35b22d5c5ab11e924ce6c187f09247324c15f45fd8a063154634407f80fe17f22b1c5630ae11036205840d0361246e3108834922f09c4087490f90062202486c7ed10c1242e09288608b7f02f413285be92130cb444044698a6611a4380490790e221aa2bcc75d0af22a8c39949059a260b32253c4c3094e1272324c6470c91240e3bd84108a8728344cc854292030cb426d48ff8ebe174a47dc6bf101d23e631086b30e6123de04981b08f0727fc236878291d717ac2e348e193fe186449381788ae72824424857291931d5c39c48678c421cc23e2c89f0a891ec60e481d90e611dae2ad87aa8ecb048435145f3924a24722d5cd291a3a) (ReplayFast.packedGroup 6 0xef41f684cf0bfd048e1bb805108921e5c38841138b52169c50689950d96016c2c9844904961c4202dca0d132a016a053c16b1411018632983a080bb12fc329405b8d961592028ca0d06ee0d92004c4550012016c02e805500a209e450486b10d5e1cfc1c28081125a13d4479887110c221a405f87290b5204941b588890ef608e403f817f03c6029c17c82ff0df60d24255806080a301745048009039212b4329838506c609e402a845510e223cc028811300ba2824479845500120724256865304f2015405f807f06d61bc2089c2e905e60cc403f405190e2218402883850012282408984ed11e6139c116892d10e21ca4486891d1295044e25681c9092e25942d4812280ff043c093832c80a3002435e86bb0d7e12b402e805b03921154438807f10d2218405f85a9024a1dec08984ed09ce0dac256805500a204cc3ed82f702da0c340a5824082270dac4388055070a1154386843b093a10fc50481330c26266c18484c7141501fe504800903921afc25683850796133424b84e709da115402d892d10e21aec02e805511e6218448382f7017e0494000877b095a015408987c90266078c14b816d061a00dc122807f029207f206ec0dd006d05b6187879282a721c431b412392f608e4224405d82d6282202dc05b030a28240b5805511e6115409182f3016a0ff402e827882470dac378405b90e20024091805500b61abc13c886110d202fc092836b02160004188405b8012048c02a887103920e1422a84ad141223cc02d887106d621a202dc127048e09e44d08653089e02cc1968093000206c4406830700b60c2c1e584970992130c10684e70562285c5188290824705ac50440f7880210144014061814e0eec04f8099035d002600480bf02d90026504819b070a054c2b484ad00c2025c0048055010211544798127024603dc196814b014e0eea091c19b0ad2015408786670e7e09dc3b086210e6d0026256866709ea1cfc2b4805502a60e1404084550c460a1422987611412046c08e88f305e6049c125832d03c6052c09183b9001213b4285892f099a0bfc283406180aa020422a844f04fa282403088f3024d066e1b586f08247052c1dc83bb080e17fa03fc07f03550186227806104e2047408c832d02960ee41dd81230bfd049e0cd8246819b03bc066881c814f029c04e81ae8247101c0938123080a0cb419d81b08ccf199c05f89648ccf15a40408a0911e6199c123805508aa0bcc06481530cea09e203fc94707fa01fa33ac4ad070a043c196814b077602a40fe81c68ccf0dac3784569857e2822229c05509a6260c08741e985ee066e06482f2832b0adc1f441538c42054a0b6c87110c1054e0cd85d9124e1cfc2fa89a50f0a21c429987d103d206540a985690dae05b441441e991b215442d382770e61066e0cd88a9115604944b2419b924e066c278805508aa114c504896503361e1439e874709ce13b422a80bf03d1114e39b87310cce1bf422981248c731d144e4445390e21be443489450767092c3ef82f2866302d41fe419b83360cc44ca84ad070a115413683b3132a261c26684ad070a11540e384a1018602cc50489a310360eac17c43b388760ecc3c28453038e07da198c91d04ee1cdc338419b8336247413b87370ce1017608582f300ba02d4059419b80aa12b41c2826d0e8e1cf419881c7070a28240c681850b42156443887850e7a1d1c3788371123a066c3e843318f0a21c448e813312fe066c14b8037038e125c50483310de215641b84037817600da31ac4490ac9165e26c86928b27282c506834f0c7216542e186c90d95163628f830708ed08b613c81c700aa115450583b505720adc0b0822d0c6202cc28f81af07ee06ec1e8836708ed15ce39f85d90bed044e02a811286630bac19888e48ab3267442388e28a9713241b4850a8a57221c179451590e221a21d2c9d305920e92189c26d062512663cc863485ff211c17f4479856e06c2163c59316fd08e63bd82390c51020604087ef14120b1c50687b70b4e16a4438839906fa282c4db89cb101a1562163c2c710e221a431b836b085f015413c8363089e02542d743ad941a1acc1d643a58a1a2dfa1d0c51f0ee206c21b2c9b70ab10d8e0e187408677021c05b41c5835607143a0433782e6174446d88d886371d1418d4329941a1afc2a5431b8b2e1cc216bc2570be90b1e163842f05ad0bfe421836d0a6e145216bc08114121fbc17f887105ad0bfe18d82c70102283422a832901022834505827900aa11544ca84bf10e210744a6889d128a0bfa194c871141609e402a87ef125a2594139894d128a169c10e82ff0b2a1d6a18ec1e51272365a18dc16b14110c4e3e682c48623025405942d7941a24b413985530b1a1122163c081141a28243f78871058e0e641be8a0b136e1734208880c858f115404087ef10e224b41398055141a0b5c36386c9043a232c16387d685af28342a982d7117a22fc25942d79416058413c8a0d08aa17343e586390ed202bc3ba83a10876063405981c5066d0b1e1b588688563285c23b826903f50abe05181f4848309040fe42ad8ec20ca206fc0df10090aae3a285930e650a160c48736847310441258800843f1eac0ae855a83d305ac43886f10fa2251430988831112202c0f4830c82d7222c2d2885e82bb282c6fa846b0471044e4388a090fa2))) (q (ReplayFast.packedGroup 6 0x35c0658336804b01d41fe89ff09e220ec246848b134227fc23a847d09e2185420385130575004e50288870d0a0d8419f80d106b21afc4dd835707fa00940df801300fa025c0d885e70bba000c3c88511035a186c2f14359865a2814504888706c202344ff807507fa03ac074829704da24b42184357941226ec342888703be00cc1ab84af0bce1e442bb4025865a2824443836107fa06ac07580e9004a00e413681b110be01941ab85a7022a12bc3b0879106b101d623e848d006601d40398224880f21fc136828c880300ec246848b134202345048475080200843c6803307ae101a200c311017e0234200832d13fe03ac074829704da24b421844078b5e1012200c48d08fa0054199848b134202fc196811b0802046c14a82828803147c11280750356013c14a84da8667023401d848b08ea0ccc19f887b10c2282401d848b011a11d4199833f10f60f5c27889ff080e037408d840106d621a2203c9bb0d7e0fec2258a0b0c2a17c427184968803023424584750802008420280330b5e01ea200c0bf09e227fc23a848d11f6225c136828d03620a0a199c4f101ba02344ff80d106660cb42008441017e151c47d440189e227fc50487ef0802005423e8a7108a6101c1fe445386220374068832d09e227fc199808d01d209b447d44418d7e18ac3ab40dd811a282408d803b002a122c23a8347068621ec1eb8a0510f6122c24685c1134200cc2d781ab07fa013c434836b0dea136c21480dc880f1fbc4ff81df00ea24b413988610b4e04941ad88ca88031afc2258a0b0c2a125c4758393026a207a1e3c039081d0ce62a48a08866f221c13e4335835602cc02243118b3621e443042bb865a00cc0d881ab0082136a114c61501320284114826d0e7e07ea0f7c32d0a8d054e2cd8584823705ac50440ed82d6282206dc01900ca148201dc01501da07bc359808d025e046c50286c70d92122c23a847d091a29c40d2800f01760b84027887102a6241c3bd871110d2136c12583b3007610a406d803683df03b436381250f6d069635f848b08fa12344d081ab006601d411982248237046c2248685141103b6076811b140a0694136848d13fe1cfc23a808d14e204bc09a8137091611f4483877b0e22092c0a4803a834b13c44ff8a710c2a115c0978135026e11f439b825f0ec20f74483877b0e220a0c1258a09103e282c249844b03620fbc41240ed81da1eda08dc11b0c5220641eb8a0882371e44504403b940a01ec50485af103e00ea076c9ff08fa1234278859b017e16942d381250c36171c0b380ed0e7e02ac39b86e703de0892076c5c702ce077c00a89ff091611d423e848d09e2139c2768a71134206ac076826d03d61cdc3fc40ed811a201407682a7034903b604681fb100a0aec04685c702ce12d4076811d02360ac42ff8401078226543c28937130e0cdc50584410c2d03b6076802509b60dac4c842bb865a03b401c851e834b0ce44464015834a14bc00a89ff034a0a94000848b08ea11f424684f109ce13b453885a90b3602fc2d381250892186c39b826d0e7e023415d8995130e10ec50288f314110aee0fd88050002112430d82a50b8e059c1888a0b045e0aec1fa840685770f0420983e4802b06941528017000200542458a71057606944798a08857728142d7879f141614bc2d485a7024a1c8c18841a5854a11cc4ba8017000200544ff848b09e229c422985af0f3e282c24c8a71002a005c22985af09161e7c50482bb08e600044ff8475091a13c427384ed141625d44b7861500ee0cd43a981a5024a16c441d826d011a1d1c4b484b5067e08bc43d835d142e0f1c43244998c5616a42d381250621114e2298a04892f23ac1c987570c15114e245847508a6023419f4473854a00042458475085e261c50489b714160e44502888706c21b9221dc017002a16bc21d445390f60f5c504443b8f3e11cc504442f811a0cfc43d880c880f02440744405939a0d1c06b80cb01e10c06180847687db16a42d3838786ee148c0d64365884e0d92048c35d0e3101f6048807c86cb0a644c34349940a144c429433b852e15ea198c5130a56217a188c5ed0c4d029e0538a0c861f2aec489430d98a61f9c637876c80d301cc0348340849b09b40e4824d0e610c2629e81818362147c0c043078592195c60e895f18aa12a43fd817e84ff27fc30a827e85f71ac429d42e9924e244a0c7c55f031d0a465c9811f056907161c381c4850b344c3f9427d940a0bd453282fa84ef27fc236861504e21e643ce427193fe18542368498848f27fc2d64241812e16e408542398d7e1732116c05504f2144c087421f941a26dc2e641bd837a153a0cdc427130d06165bf8b93023e18320b4cdf51bd237e4708821e82cb21cc41e400782ca05a4003417f8592195c60e895f0afe140c4778c4b0abe08dc3214127912a0dc2077c1910b7d00ee505844b09260f9c17e82f3007603bc1d041238a6e1f8a004c85b00120b842d28055024e145413c836b02460e1a093c0090b4a14541b5842e824702542274113856e0bd2053c4cb0795020629e82b707cd00264b28009141a169c2d4808107320df45058a0900a211243cb8710810316a42d38009141a28240918009141211540898a0b017e029c02a8a0911e609e41ee808108aa049c1b586f0824f136c141807f0236047429e814b0eb6) (q (ReplayFast.packedGroup 6 0xe82031c06306ee27fc4a587a2813b008400f80190b820e8415680da810315bc331825d00eb161c6b2406380262814538847d1416112c3c38065009213c44ff86150c72046400e8033091a122c4d085af08ae11d427384ed00ea02341c0817b07fa06ac15d81ad007205141b5836700c61ae413682690e6e1c643b083e702e6092c4bb80ac80eb004c23e8a71141213c44ff8a0701021d1c03a87b68103282c50389ff0c2a115c502844b0f0e019412f828306d6264203ac6f10c2a16a42d3821d112a220c39e871d0336262c4b9812680cb019450540738896019604081b080a7147c0d881fd01320892009c0130502282200ac23102f6147a009c0150026014c4ac85a90b4e0ddc4ff861500ca1b1c2f285ed04aa2824443879b136e0db43044065824a1dec1f64015802a21ec1eb8a08802b0054019848d08ea27fc2cd85a90b4e014c1bb8a07011a01dc245833f0fde0a941f680750b9e194a029ca0902aa281c443836100ca0234029406582aa281c2cd888706c20054019848b08ea023419f8065054a046a032c4f10b36281c0468015006627fc245847508fa12340fc822901e201d2029c4f113fe225c00a8033140e282c2cd85a70b52122c23a847d091a29c419f82a500ea056411280a907ca104c05086cb0bb2014a00aca0709e2166c05f89ff0c2a122c23a847d091a045c04486b5068609b4039806511f6089c00a8257013a1d844bd873681430fc40ac83bf014208920b3c6b30d8105564798a0882a30c1c49140fd843a24b436e401393fe004c5038009140a23cc504406f852e01ba034ca09110e12ba009c0130916020c03d406382e205bc03b4013802605242468a710285004e046806309e227fc23a848d0d7e1d5c0b383930c56053400985a70439018e50484f10c0a11d42458063140a11544ff81510b5e101402a847d091a139c2768a7104f2055419680fd00c6281430280bf007609e423a848b08aa05442d7840500aa29c4034832d03620cd4377824b015e10ec05640fd845a217c41d851306920ff41d98613089e02bc431809708760d0419f81b10a0e03f418583550561055613c815480c7054427889ff091611d423e848d09ce13b453887af0332018c4bb8a09110e0f5c342828106c2145c3c680bf06ee282c07881ab009a067c13c834f05f218c412580a90341018e27889ff02a606640a8848b08ea11f42468a7100ee05340b38a0904f2221c1eb828106c20fac19f87ef00c6221c4ac879b136e0fb42a083390d8e06a4288406394160d3c17c863113b202bc054806300e906861fa80ac833f23ec0b3822903dd06664ff847508fa1234278844d033e06845058199117222ec09282811411066603b814d02ce088c504809702af221c231415193fe002444c8a05110e2822099ca0b036214f40ab40f1940e0a941b0833e815b10cc08a4091910e0f5c3c887130c5101fe04b82fa80fb36640f24077811a014a034c36b110e28142d7845500aa01fa029c07d002627fc2458475091a13c430a809d00f608cc029893700d227fc49b86150d661cfc0f986c11076265c07880fb04be17dc3af85a70ca21f743be88d9034611b40f6886f0f6a06644344069858a08c41ea85f7086214cc09984490e621cdc2d386510fb9014e029807d091613c4246847513fe004c0b3807b013a185423e84e709da29c401982210d661cfc360883b01f6097c2d38235035601a40a2821b0fd101a61df853d0b4602b40484053813a004c4ff848b08ea12342788a0b00ee01cc1f58053026e04d40978a09103e240c3f7806880a7014c2d4886080ef01ec278848d08ea122c4ff8013141601dc00082a500a616a43db815080ef02745388033035601dc0dc80a900a60eec09b81350fde207c50440778066282c27889ff00fa004c23a848d035606e40298077136e282203bc03303560ff423a8a710566282c00e82a7077610341e78076856706c4196803901d61d5417b4133806627fc245847500021df4274817b0356092c0d8878d128a21a409987d3060a2814027827c846b27fc30a8001054a189c1dc8651125e17da110c7d90ca608d43f4809114120a941c883b9140a17fc479835d067d02460d58039028a172c04883be82f70074019800107fa06ac15d8039052a172a0b3c897058a23ea0a8c34b067d014e30a844900a604944eb82c50e61027627889ff0c2a01f4009848b08ea11f42468a7103f2005401286b301f61cfc300883b012e097c0a885a702ce01ec3138a090002027403e848b09e227fc009848d08ea07e403d847d004a00cc35980fb02a2059c41d85a70c4e00040d580151412185439f825f0c0229c44b789b7141605641598a0b126e1df427488d9049605ec1f9822114150ace3f4801d023200e415982ba813b03c40558987013a122c03d803308ea29c40ac87e900ea007417b409d9416272c1d487ef097a0dac1a3809d01e60aea17bc29505750ace14a80ea828b00e4020841b083200da08dc23100e903c6359814481bb03c417b8049009e06c415981aa80fb166c2c2407580f60d0c19f81ab01a206c401c85ca807709e41ee40258126005639f86b311f61b043b082268027052c504811b007600544ff848b08ea12342788311011a037400980dd1412046c00a848b091a0ccc4d0802508561002012c0750356013c012885f0a26) (ReplayFast.packedGroup 6 0x21e42cd88608aaf1cfc47c45498f5227fa2a3c6d901d113de2f684f682c71f0c434414f8b4e16a41bb883913fd043e0e3865281bf053c0b140ad821e0dac05640d9865a036406f436f86de0dc443441fd815207f22a2c64d0dbd01060d8832d0082136a2a0c0210032099428f8087038207fa29dc0bd04ea0f72297c0bd0505140e2818a0c8403052c28f8200865335943268328829f053c30743ff811a0ffa181ca0506060bf2295ca0d095a0dfc0e380a6894312c41518001071e1282293c4f101dd142e4a788f51022191a22cc36908b2142a291ca0b05722002290c135025604c4316812507210ece1d985fa8a3b166c404431193fe04bc09589370a660c4228ac0bf017a1cba283c8bf117a242a277c27508960da426784ee8a070e3c2084501898e344c22e44f98a3e13d618183008937304c2d684a487970c344b042a3893629c41e54051941a0144151844889c70064010878089a3252c48e44078c5a1c3a0f7c1ef033103062038d8e816303040588822899b282c15b83ef033d021650383170109131e33f8681102234d225ec2c90afd12be2cd8887100d129660e895e893325840e78c8a892f0e64489891d071e1f5224ac8a1043d124e25d865280e301c419680cf0679062e1bf818a891b22c446b448b8e4e217a23ec125050111d6505861115761892239c8870f221772231c7890ef2232a229c95312b511066368c8285d31544174443b90aa11b2219ca051a4e15f44b5442f941a0764208442998c2106e62582370ac51066492891c847708ec5064413940a0ae442e42d98e8a0b620a7c14f0c050b6631082d8882328342658298869b004c0d640679b1e0d346c8405f80be019c2b6440d941a1b1c10f440b8c8208dc321440780663642200c98d1356170a1fac62d129624421acc92d06b10fce3df87bd0be9041e2568106829305243f543ed93fe1cfc3d0416d940a06c40b682b70a690fae153840a879f176418843bf82b20f921ddc21f14150ece54c85f887530f9417d85cc872f02fc42f43918eae21f21c4c14d0861072e0dc81ca86c722cc48143598c420552133c2670a010d5e2a8854486a316dc0018198869f221c4c843498d96239a1a3c377043d0ce64a983388683023403143398aa217ca19bc2a7047e0cf219aca0d09560dfc05343339416132c1bf8786847726dc11d8aa50b990cc60f28329934e366218fc61f0e010c464ff861b0be90c3e10e80da83db09e402a81ae83bb132c0f641db83b607742d743078d2227fa182c6bf11090bfe4cf8a0c85f7134450589c714110aa61548a0482af025c0ab8a0885ef093c600825085770bfc4ff40dd81ba28120f6c1ed1419063e0c7817e8567071c3ff42ad89f20c1a0a8c4f902a10a8e09a89ca8027228c00942a192ae21b214fc39703b61faa14cca0d094a1252143c985141901ee18b807a84831d84120425f8ab2281a12ec38906c509561b583b2833306646c7423b8b22283211cca0d136e25f211ac29701c908b614c85c2845324b430c8914844f0b8c6cb8d990b0e3594325422391421642110c239141907e631089d683df078c2db41ed8ed216ec55c85cc835318d450641a5863e18220d1c61b13ad06867058e410ed5067e50583e7149e0f8a0cdc75f050d06666c888450e3d05ee14b85f482e70df438c841e82e3045c35a416f854a0eea070c0e1141505a63998aa30e5d05561878914828b229c474411b8bde27fa078c281047503b6506832915721f2a041c6cb141901ee041807a81c30adc40040db8c42149a06ac5611b3903261b586b6813b24942aa40778c4227fa035c2650962073c34f4063839e12c44024033909e215c50c40259416132c1a840159bea0b6c6fe816880271df4208400188ea123401286b30002003c00b8033034a0052000c025091611d400980bf07fa00042978a07054a10ba00ac5570b81004e00a8063002628142258a0b0852123401286b3091626842d786c712f611d42cd8125000206ac027803700d6240c504406b940e023403b814d04ae259c11980e10235018e278848d08fa11d44ff8615004a1acc35f806b00262814245851310c213fc3c680ed0506014a00ac013140a1234012848b134216bc363897b08ea02742cd85a5024a00040d5804f002a281400081ab009e16bc0318404802b123401286b3091626844bd801308ea018c503808d00ee095c1198014813b004c502848d09e20094359848b0d7e26842d789ff0c2a11d423e806b013a004c502851301da0a0a04ec0530a5e1012031c9070d421c42012c013140a13c44ff8615091611d423e848d09ce13b453884571412018c0128131037e04d42d3860b107614743ab809d006616bc064801309e227fc30a845700c600942d3883b026204d43058757140a06fc246847d08ea027401985af0092144c14183fd014202bc50540c980a6036c1fe81ab009e03240278429088600dc28984db023a03544aa40c98046281428983310192037206dca0505460a7a057c94b11621e8a050ca0508960ae4179406389e227fc30a863900262814245847508fa123453881b90b5203ec1c9851d013a268401981ab0b5e018c0298a0500921edc2898a0706960234243833f015e09f2031c29f05421edc503402589e227fc30a847508fa12340318019003e008405082330049028604e88fb04da))))) (q (q (q (ReplayFast.packedGroup 6 0x221c1b04015838e12b432981b9089225ec2ca801510f60f5c5028079065a1eb200ac0e7065a01e4048400d93fe064c017802b005206e4317801507aa003431c87370e62010450486dd140a282c2258a0d0ec20f742d3821d00ba04643d64041832618bc00a8a0d001a1cc44ff85a7037203f2007c5bb0f0d00363178031005200ac0c9802f141a00540e481b90892010402889ff11f60f54008800f001a13a406a810b0496112c23d82550a9a0da4064829510d21eb427f811901fe03e42bd831904d613e2085ca0b0026282206ac69f1411014650689ff03721b2402080511409023e4ff893702f2038c09181b480a3254c1ab4041832627fc50680150d6618bc1ea81b908920724017802b005201442cd87ad0232045c06a810b015e1acc0dc84490d8e1b240e489ff141601e42258a09008201740f1814b092625c40be863f140e1b0c461854910920a2c04784e50bbd042e1b58295141221a443884ff140e12ec249832d00f20cdc4db87970c11035650689ff140a06e436480fc80a306e4506819308920054317802f00561ccc3af875301aa0054506862f03261ccc3b086b307aa06e422486c9039200bc01580310a262824409810b00a2023425d85bd008201e445c879702ae07a4212841507d60f82028ca0d140e1dec33d80511416112c12a81cc81ab281406a836b10bd03561208a0908e6221c3c887b91356119443b844480f3282c2258562802b27fc0178029002a1c743728a0710e2218200ac1931916300412889ff031a126c2e3873f18960c344b083cb18a616b4609874516fe12f431a84c7005e00a43178457030a34742f18667033a0054504888708fa1b6c503401599161d1439f85ad08ae061468e86771a5216ac6988d6d0bca362434d84d71a52281413687450e7e115c171811f17262dfc62585ad19161ae406a8d13023201e46d183b10a7e39045048d79038603b46fa8c610d4608dc166864b055e079400a86630102363c3508d9089af1b6c503419d93fe1d140ce802f005209b417186b9023212ec50483bb0aa6135c50546e58e3a02344ed887b10c119de36d8d6489af108c36f447d811a0d844ed42e3822e26e20cec19d0aa628220cec193191627fc39f8c4b031a3004128849b18a616b4609874516fe12f431a862f08ae061468e819d1a5234c42e3830d12c2178c2d585e51ac635b46c483cb098e199c5038de30dca39045058df508d61a8c5048d790b0e360c6cd8d9705c60f7c6fe8e0f0ed605746f38da303c9067650489ff0c5e281c506873d0336067445e88bf08f906762e6856509ae067433b873487770e641be83ba8dcb347469485ab1a6235b42f28d890d360b4c6cd8d9d0b0e35ec6c146df913a230236ec3470b4e1cc22bcc5a50af11b5e04687f48d971cfc18946c5817601021a4c34914191b06010801f003209b439f83a08c6718cc48946bd8c5a2442353c87b10c1134e05e84d28b9f346c2e74571823e2dfc5c98c8b13fe16b460081850ae2225c630456b835a085441f406d8ec21d5c036888084ff27fc39f827e8287003c37981428a8b21e43dc43299a3a15aa06fca0501be2822157c545065102a605482ae8d4321643a8469f8efa1b12115c8f70455031e06388148ccf26f433385e08d230b2424d8c028d0316b44d8893c8b7b08c42de45ed982617b233fc247127919d64d485e70ccf20446984657812a015419680b909bd19562d2868e8ca3064c022457590f215d22cac88b0b4a217a1d4c21d0dfd0176505837d0ac614f40d8815906661e1c1d4859503921acc02e405780ae0f42323c37d0779190e35f869c85930b244af86450ffa12f2320c6a7102d037e44380de8c7f1a2c184463d91a2091c49e4635932622dc11b46319802040a313c86f10d51896505844b033d0e9608183a51725188e37989168c3f28340ed8334879f27fc49b83ce8c370bac30845738ae627fa180c3010616147a2c6c9610a010c06180858c8c27171c3f3454d940a16bc2a681aa885f2834278842e8c23132c0e384a08c1f12f449e43cf8a660f3a305c78510e21f42300c88710bd17e60a785f38d7e1cba2f8cc61046e17be63482ca8b27322c4ff8c01112e16b412884a50b25040e081895f0c8a1ff44d845ed8ade3074322849b180626c21e5c5810795164e2c185c70cd21f9c2c945e79a9a22922f2cd4d11e117866a68654898f178426345e38bc234da22ec45d098d173e22e8d3685ef0bdc62b45cb85ee3162005c2f70015093e1278c568b8f093c62c4583849e002a183c3070c7915fe183863e8adb0c1c62a42c98592160a231c2c90cad040e081858281230244502440b88c606b2156c2ad08150d1e1a38a0c866f0cdc503418f855a063a271c6150ea61cf439c42238446283224ac01f09c5070e24a8a0c8293070c0a442b386fe0aca2b4c8b514190a8e1518a0c84931e6c06f411b99160b2432b824f1726047c08d85690afe092435389610ada0c1c40b8c028b732e4c08f84a88aff15a42bf42c7858e2e4a1e7c9ff0e7e0f3a2d1cc1d048e257a1e5c669079515fe124857f12c1164e4b0824887970f2c12445918c32161649689128aff31643f344538c5a114a2bbcc61046e19aa2b7c1030cad15b662c8c55074511066308237088115a60058c590cd10ece1d989fe8ac7282c1be84cc834b28243cd81a48ab3) (ReplayFast.packedGroup 6 0x8b2001c003015e04cc01f84551412000c35983bb0e7e281c505827902c218540e6810b0312099c27781ed02860a0c0db803506d60d9c04b871908f9042e001873f0d66185439b8671125a042a0a1c3dd099a282c02a81b90a7a06c417d84c5033e06cc12583e08217042c48e41338006282450283690d0a03f2085c6b301f6155c2d3821c807f000c3598621125a161448a850f117e049437b8670800728240b58a07141a000c085803f031a1ac409986150e7e20e4282831f0cbe050a099c18d0d62281c5068003007e0e1425581d1107204cc45983190cde068a0c6ca0d140e000c085803f037a185439f8385125a04cc43386f70cb615242a7814d052e075c0c682ea837b281c39f8a0d000600fc1c284ab093e13c409985b082870c542a4814d02860bac496818d052e153a099c7ed1071042e01f8a09140a221c3cd873f06f621a43de87bf0c2a0aa432f854e80b3148c14d403f8c42282c5068003070a281c39f842f00b20e5423888970d16042c01f8093007602ec311403f88e20e545058385099606e401f8549031a05340a182ea8217283403d83950166282c2658279070a0cd430f81c90f621bcc0e6847b021501660018a0d140e01ec17783150166282450288870e7e12bc4348a05110e0d84505844d070a0be41f883b504960584265861704f224b41cb80590266011c23281af0f7e06f2177ca0d1416000c5038385085e0cd40e4873f089a0ed439b824b14122814443866f09d5042e28481b88007000c2d28a091116217a001c35904f2283450584cb02c2281c300831506fe188439f8a09125a156422f82f90c2e0fc400180930216044414a80588007283450584cb02c20dfc310892d08be185c17c83f1065a14f402380030c4224b448a873f017e02f439986708007136c14a8a09077a281c50686010ab20bc4505837f0c4224b422f82f90a7a011c1f880c70996058430b8b930ade047c5bf85f10b8e15dc19683b51af211ac6fa8e171b4635946f184db05de34a40018c010a1a0e8c19282d50a02136434981210d46158c14d85230ace383c46e83b10e9626a468988c685e328141e9410b817602fc05e882f0c45016604481e1065a09e401d810b01d6016414b817505e10c964b083791915000e001873f1b1e16dc19285d502f603aa300ca0d14161884503873f125a245419a81d903921cdc33845f19802040a019c951006517be2ad85228bbf1aa41ef85d388d637ca2c4cde70b1116ae6938a050afa1a322cacc1d0c89162e3558e0c85b70b6c6ff43df87be1a922c4c3df1bfd160e6c48d9c8b03361c34c45798b0219aa2bbc5830cd1002e00586688adb1604334456b9c82162a233ce4108cd123e720848e8ac7390c2c545459c86119a291ce43091d065e42f819710c101b63ae806c8a3314142b54201803608021ddc385077513d636b8a06879f04ac1e7430189ea0c02275c7a7140912a628684a884cf13ac133447385c21942183c50d060d0e0e2398a0882930e0c0a4431f8b520c7a286c2c90ad9107e497841e88fb11f41f241b5972630040818b7f036913f63a1892903e113e602380ac8373282c22d81b889cb252c316891889af220c31342f1940a0dd417844b789b21a521caca0b072a148a219cd1308650dee1bd86730c0511f617d89d1033d068e18f81a288f7169405f83dc877b27fc39f85d9062218842a486610cb60d5c35883bc88e3282c1c7852302c2115403d80b303d9063602a818d05c200da21fc13903dd0bc650282f112a5099e21f84b706be099a1cec00b0aed050e1ce814288af344c5028d270afa26ba222c67f11a110ce68d8432885b18b42bc44239152146209fcd27140a2604211413b804600840634139827204ec43a413d827a04fc43a44258032006c06344238afa26a212dc1c9017e096c433441590e213f21f5c43f07c3200c05643bd8b4e1bda1b4c5a70c010d562858d6c86731acc50643198c4205a2171c2af0b120b2a157c93f0be10a2e6b289a884ab253c2f242418b3615120f2c621125a24520e6c0bf017a1cc20dcc75b00c906d602e856d18d106764c080c88327363c1aa8d9082cf346c0b34183927e264a0becc530bdd059e2f1867482af02f46454123817a02fc433410b8126045c08a40f983060f02066c87b10d100c63168338805f22442e9402987f6112c35e401598c208dc4b6400d832627fc00a81b9001a1cfc41c80ff0fda1ac43f0400d81f20234014802f0ab2042c091810b01f2023400684ab038e16f419680f9054e00345048385006210b421183bd0c020332091c0eb10f62182085c9ff037200542d380ff8a0a20e207cc9ff140e0054438890d10710186256806081ab26c43ae8b9281931ecc2f34091846e1d2202bc5ad127e16b46458057112e3184634805d846e22da02bcc4b0c69014615781e4805714dc3924015801a282c00a8385086e11c200aca0b001a0e140c989ff005e00ac018862f002a1d142cd86430d3a14340e484cb043621fc02886cd14110146502844b019201440324015802a2822028c05709b500560c9800d005e00ac014862f1416132c1c289ff002a1d843ae80510f0e01e41ee832d0d8a0dac434887b01cd01464ff81b9140a221c28b80fc802b059c00a873700a2059c0e384ad002a115c3298079065a1eb2028ca05110e11f44798a068083)) (q (ReplayFast.packedGroup 6 0x281c43880bd070a21a431b886106d616a42d38275022201cc50388f3141101ce502852f00e627fc07f407394160ccc2658072831714ec32d407f936218ca010ca09031606f40c584a30d6628244ff81f30042282425189ff00fe19445024021864a00842c8875306e2122a0ebc9ff0c2a16dc1a885370d0e052c2a783f1083d064613281c106f20804196407f94162824251860509de14ec22580030316064435983bb04ce09d46898c13172617b42e58c01136218d44ff85ad0ad219940f9873f0c2a09fc08f80bd0ab20084496865116fe00ac69484a90b6e0b8c22e807f1af21acc1dd8de31bea368c2d485a703ae150c10e8c611aca173415681670b2e0bec3c5874b02421e1c1d880c70b7d01fe42f84e30a26065c444864f06e21e0c297854903ce22542998643043a13143bb88030da601fc440419193fe07cc39f86150d660e7c473845f0bb222bc4d58549024a193c42f418b8946062c05789fe8317282c50484a30c0a1acc4ff84cb06fe08a450484a30c0a282c265807b04ea07644ff80bd09e21494061819104c2098c32f826709e2282c1bf83330a7613bc03c81b108e60a0c0c583670e32009232fc651140908a61e98591140a08a4393853b07f6144c32dc52f0c851946342836901f917f62f789350bf9190e3c380648bfb0ef42f245bf926a17f2251c64309460d644ff44a3941a13c40ec84a3062e0c540c885be8c87283450480bd1416190c2ac816b06fe18b426589ff07a624b45028915066614ec1fd80650506046414a83788c9b23cc6944133911604ca322c88710e221a2321ca0d071e10ba2c8c7050b2218fe2d385a9043917f66c188dd0fe20572176c87105d90b764d882dd097915d611d85750bd900ae01589fe831712ac175818a8aeb2dfc2ba8b928ad717b460989ff180216b44d885fc86ef1a141bb44e986b613a203eca050afa359449c807c836706cc0d840ad8f2e02b2222c5230ad6156a121c243088907b64a481ec8c7b16e435484670536123c2ad8e0b0552162a31cc2470c650636449818c85530aa46f1400b85ee002a2e5c5cb001518d631885ca8c67060c02e424382761094121462f9af2189a301c74b077a161c30146278ac20ef46c18226833f0ec40cf42a191120a82311c74b0bc9067e29f819e8c1f349c502893b0c1d179609083b10345178e291829a8ba709542c080590242359435185870bc5067e2f2819e86ab0ca41aa419f9bc6067a286c50d1136167a2b5ce0b0ba6162a0d1c8dd07be068a0cfc5890bbe158c0cf829a85e30bc449941a38ad617140d1419f8a4617140cf846b1be61dca307c57d04a9016612a89350bde0ef402c46039aca24d2238c55108e11806705855a8bdf35e42cf45eb83060c7a238c85108e1016609083b100b117964bc86a90ac60a6c29182a90b89178e3a585630762178c14d405991ba0f7c2ea85c500b1178e46e85c50a4502de00d801f016d119e70884668a8b38442a2419f9c22067a2adce110ab5178670784668bab383c2a245c59c1e067a2dccde91bf116ae6f386ac8b4734742f145639c2e158a2b5ce170ad516064de85808b3f17842c044d989b216022c7c9bd0d25160e2f086928a1b178434a43a38a1a0e8a2b4c93f0745142e28585e48acf142c6b74561929e35ba28dc26d04ca1cc228cc8510a31080601182008a1f16e45c9811f0a19038649580e0879f04bc1e744f385aa16aa275c3cb0b550b3e4a882ce89cb13c417744d5910e217a0f7c1ef076112ce6fc83311bcd127e25881c706fe029a238c47103591216506898913561712200c91f12822472010c4011419006600c8020821720b46bc810a807f282c6fa846b0d4623746bc803e88fb304c16644718bd613ca22fca0d08be17320f7c1ef0e95117e55c85c2848b04ec12241d7941a08740eb415d941637d423586a302b9111e324833080eb1fc403a8330887f04e42db4433915618ca1f0c89f09c90cc63268330877b15842c14245884a2784447418182d6282205bc0230d160602045c08b048a0d4c05b41958a7a06540d842d1989630041648c5305a2312c31a8246876b109421f43958c5a0f521c6c0cb05e90dee06389b2869f14142c742f989aa3182129c485141903264d480c90276109412188b68457304c17c402184ea070400f802104a6293c11543258c5a24844a089148633086c18c431f859608da18cc253018d0be64ff8c010b5a183a178c4331ad905766f1846b02b90bbe30a851c8343383c0d042db9bd20b6a161c953114e249c22342a988d6146a11dc4630d2107c66c188dd0fe207c2116c5cb0fcd07c67078de71bf206861ef81a083db096441a415d9bce383c0ae84670ab6123c14d41d7941a26ec2b441d19726047c18341bd941a22c411d41b78b3e1a3a0d1c48f0535067e70b8566831b383c2ad41898c26168a0a1c3d31a5104ce2cf885e821736443a5403f9c1e360c2a287f10586379c01f40e190e61d340f8407d9aca01f4325863d0509025e37586ed0bb9000e4ff8097000628240048a05110e226204bca0900060afc001809701c200ec05f896481c3000c502834f1411025e0018097141a0eb41c688bd0965025e4ff8359012e000c50588c9066603840d8899106d60a0c05f8964812f282400188f31409000e00189fe807f05742f74003800605ac5044035884e) (q (ReplayFast.packedGroup 6 0x52c182831280c71afc3ab8169011a18b40c486bf09761d5c40280a90132173403185f90149026604d809903e906ce1c985210e6e087436885da814b1244241877480ef01dc28d409f813e02920b4c26502d106264dd8a0880ff040c60985ad00fd05f640789fe82d309b41ed89fe82a3040c0be40e58d6e033407240a5814a07d2094cc4b0ade093c2f6830d182627fc60085ad136217aa08dc087022e03a207fc9350f16038608f8b9305a205440018c1281bf12f44d88b7f05562e4a051c0a303f902ae046826b097207ea04ec1bb036501ce1c282fe80af2374149402b941200ac039805711ae1fb44b2405781be34a4502809d0042000c0158de300e621c427e842d172617b41928c13141637d423583331b4615644b2899116fe169c2d488830522046c6bc80ab085a2e4c2b78c8b13fe09fc2b888970312015c3b1893b12c2131c4c085d2815718b4359821d0e76109c05540df91e601ca04ec073005618b404e8423115604940f74073941235940108003005610b45c985ed1826037c2ac8b7f0522046c0708559085a2e4c2b7862d191627fc13f857106b2225c0c48057141637d41998961098e11ac3b1835100e6378c21183cf118a087a070c02b140a0f4c4ff40df804200ac4ff804584ea036a015ca09004227fc30a80450e7e1cdc35780df13fe185413f8a0710e21cfc434888912ca00ac49680e1024a2a0415d812881bf037c01089ff0c2a011439f87370d6205a42d480fe835b24ec13340df8042000c60989ff0c2a011439f873703921acc35780df09560e146bc889718c209fc08f8c8b14160ccc03c844b0a060cd41a88763065a1ccc1ea8559017e06d44968435083a10dc0d68125017e132c1f68357052e0d6c0af89b505d506b66f181ad1aca241c195832f05060ee41e2814d011106b62c98c8b13fe225c60082510b5a12941168961098e18542ac873f07aa15c42d1858f141611ac6fa8da313521d2c1d8853f0d46237408887f10346360a06fca0503f228144438d7913fe185439f827f035a0a844ac879b01be119443489ad0fee1efc3de887708dd06b6010800313fe185439f87371b461abc35881ad1bc628144798d651826225c1ce8c8b180209442d684a5045a258427984af16fe12f402b813f09b204841c286b3039209fc5058df5099611ac28186a30856098c17841f9940e21c417641ad940a221c4ff873f0c2a0f3c2ec81ad10d21e441f98464808b011401081f88533067440889a884cf344c28541f993fe1cfc54e892d10721fb4459846903f1096e3d9858283df21c443041db89da11442a5418b9826062a091c5a9081101763f6891a808b2824505838f09961d743b0805d0896096c09181ef095601741998a0b071e132c3ae876113fe1cfc1b2831503b60a6421a8437083a011450584cb02460e3c3b0875d00ba07bc4ff873f06660d9418a81db053210dc0a4404585d60ff4022425b940e26444b2836b017e11ec1bc41db9416112c1c784cb03b61bcc12d800d07ba099a1b2c4ab071e132c23f861f066a0d9421b841d04b6011602283dd1181048e02e833300f20cb4505838f0996008435985591416112c3ae8a9d0ec227fc496873f0aae09d4091847b123a190c32c82830a9e0a5414b80e683df00840f743798506190a1abc5a70b5204942a8877d0c5107be4928a9d13fe0f3c2b9865908320d5c45481ee86cb0cd430f83810de501765028a0b071e132c0108003191635e41bc8da311e6281c6b288410e461c6c1b2839b0856098c505846b1bc61d5c1ce875d172617b4116896109e6349c6fa827f00ba075c0ce85970eca0bc21cdca0510821c8c1b28a0b09960f62178cdf506a21d2c1d888dd05e204421b2c3690ebe1d4c54e83d70d0a087443b886f112a0d921bcca0512a62a7420c88ab1152049426a42938baa1dcc149437784f611621a3c5d5052718041494111941637d4235811081f7283435980fb06ee0d1a1a4ca0d0d6603ec1a483778b4e20ea176c88710d101d603a8a0885d3165c31142e39b061fc42c485df0c96198c2d58545088a0a6a149c523053509d631f883a843f1cfc31680fb10ce169c17441ef8b4e07e20f3c21f06d20dda0d1cd1306a904e64638a0b08d637d43c581a30272079a0d1c8c71aca282c2358df5033a1e2c26c81f3024210940f781a284cf0114321426394160fc41df42618e9610fc301422982420ec40d1ca0b1bea11ac0d1420194160df4225864305060dac4c841f3935217f20f3c2550bde180c2f241b7917a22fc0db41d994161dd4312815908f1022604486b501d609b414941bd93fe24c434485fa802f283403d839b03b213c429380170b41062e4ff8c010d01050e41c87ed12c904463b985d50c02178a015c92d0056044202ecc610ad60172088c2ed140d01ce6d185a3135212dc09086a30ac60a6c29185c511ba0ec433c8935028624ea010c0730d6600845038999031601cc3598021140e26640888021140e28144798a08831712344c883b70f6e282c1b585a90b4e232410e83a90e5a22b450283fb03150446504816b0a760eec43887b710d2053c1b58a0b0a5e112c2dd864280e701cc3168a0d0042281c08881bd14160dfc2658a0902d6264429d836b0a5e190c1fd876f122906f60398021140e0fd43f68964822300845038a0511e62822039ca0d0042) (ReplayFast.packedGroup 6 0x25605089ff068e18841a48a0500ee154c50587b70a5a15642c28861140e113c1cc887b09fe12ec24988e5092a02540fe814f035602c420940b59116217a059c62105f102861a48a0513fe002450384bb13fe0d1c0508a0910be222c1a48a05001204340e480f1140e0d2c13c836b089e02542498a07011a281422a825d0b5e037417982a5016a0cfa050ca090aa6282c4ff8347069228140048a07097601dc086808d0a5a217c078827906d6113c502845502c2025412e85af014202cc06e809f035d045e50282df08250436504865501e2217c1b5811704f204340494349850228221a0c62113fd0cbe4ff89490fda20d20fcca05110e07e2195cdf51b4600ac6258a050f5e221c35b8b7f172617c4231824f0a4e322c27585971a4e0c344b0819d0e960ec42cc885f0b520da4689857d0f1624d46c187f112f21aa40188de302210aa62d2873284f716e4197827b0552162c2ad40ef81de0cfa0a7c0bb029d03ee010802b01f50c86015802106910a6e1328021068109ee14d832b08cd07ce14d83210bc1016613685b501d100060f9800100b1096612c847080bf000c02f41db84f6076a1bbc60314110d9e1c78001085d05ce0b9840c8473008439d4201840208e21b2c1c70002129a0c3c021030d0d7e0e7800109f50d5e0108640868f00842ab8a0c868b00842a0406b804201aa1a1c02b075905f6625817c866b0c341e5858c80ff300403f433391ba0c4e35183130b8a0a6e14d848f0002148a039c00100e502be0578a0c804b0094506406380c6283202bc00100ad0bb61768a0c8137026c506418983122832171c00105c504460008110865f00041a341e783ce28320dbc1b71419005e0008016833f00040cf432b80021512193c001093d0c8600085d4862700042b1403f800200fa161c2c31419094e0008252828b0514506430f89ee28320d2c1a514190c1600085028607141c5064301800214aa151c00105450bfe0578a0c85f31d9c50642f180021042173c0010669066e0cd8a0c85770c1450640fd81fa2832053c001014d0ace1c38a0c8557207c506429f91da283214ac80d14190a3600085a0844b1c1c506421d80021272105c9ab1419081e45e8a0c840322e450641eb8d9228320eac8a11419072e4538a0c837f263c5064173917628320afc8bf1419054e3638a0c80e701cc50640df926a021206ac4630c26110411d824f0006312a042c0851411030e06a80de810b35e42c38932800300ac0008153140e023425680c3037e075418b89ff0c421614496830f12f616a41a58077010a0d1406888050fde0a340d88531017200f2061c1c7005600040a98a07011a12b44ff83590c4216140f28145073225ec45e88bf07f604941a5807703ee2394402814d0792030c503808d0af6282c25681ab07fa00e408d86df036214f41d780d10f9e120406583e68187281c06182a509e9054e00087b70b4e16a410e80db13fd03460688342829f0cb40d8803901d5041621e86de81df20140e540d381960cf2043c1c700a605a44ff406d874a304c645807f0c662e4c3ae80de804b30040818c4b182626c40c189ff109a05fc0c582f916fd00060008a0b13fe02ba000c00100da281c3088317018603bc504860500da021c0e38a070c220c5c1558025099616bc0af822501a607ac21c829e81a700ac0e3806d140e0234472402580da00ac04381c7140e184406184b1062e0aac1c7800113fe054c30a816f09960ddc046844b040200041c782ab089600ac0e3806d140e184425889ff125a021c0b784cb06ee023450480bf029e0224012804106be0d7414a828303b206c41fc82b706060ac2012c02b038e01b4503861109620aac18b80c3017e02240a789ff0c2a021c0b7800109960ddc046838f1412112c0698119050600f4073836704da09ac1348297007217d40d5814d0e42077c0af8025020a04942748172840305a42898841069603740af82bb04020c041358487015e034a100c53507a20adc024805281bb0ff406e854d05ce07ba044c5c1022e08cc19082570111034e0ec81b101e6034a0b4c6c110fd021e5048605055601b45038611062e030c22584cb071e000407789ff00c61afc01581c70c2a1d5c04c85f90a2a25a41058207041e185c484406d84020aac50484cb0056071c2e0884b0002259405f809300da08cc04385a903fe0acc0b4832712ea11243bd841484030aac43882f1099625940a780bf040109be119809303c227fc30a81c7104220ac09e826f01c61b0412b854885e3169443042ed8d7e1d5c39741ef83de136a15dc7f90be60892155ca09140a221c28b868501fa27fa149c14d076509d637086e30bb908fe3e7823f0c11098e2248a0c8133099404c418f93fe16b46098c010b4a166c5c98b7f023e063a0dac78b036908b61c58a0c8367227c0d94035806a2832110c265106d087e5c985f0843707fc0fa84bf0392170a068c0d109e907f6505845b099907e6438886883df07a419641b5989606d20e5c343007a0a343f241b5926a090c0d141b38c2a249c268417d83060c7a0b7c4cb043500be4ae89c3005d05465068189044102a60818715109a15fc0808b7e814b08dc6308c4b0ade093c2208150813712ec1cc821d02de072a04cc26d02f9018e3ab86bf031218b40318021005606ca031c4bb00c622f445f8125011a)))) (q (q (ReplayFast.packedGroup 6 0x4a416a8501014206744c080590ae202f45044059814e282c2358df51bc6344c02c40bd814e11ac4ff86191bc63594503829b00d605346bc84d902420c4c46e83b10e96363c6c8835110ae213c34187990bed02d64ff892d010e1552022c0210056011450640a7814e05144ff40b38ec60d4418e40a788a627fc0538a05124e188405a40a7940e12c44ff892707c2282c05c80bb0dd2029c05d89ff124e281c05e80bf005612c40468621062a0bac4a381df018215544ad88a901860e44417822101660504162865d0525030e4ff8621140e35e44ad8951128202fc0cb89270056030c05d8315128e21842298c010ab22dfc16482510b8e312c0ab83351a520c344b08d650b5a03840ce84d9141226fc6d183e11bea282c00a816f03460ef46c1819f0fe2363c6c8835110ee215c2eb8276814f071c05340c382d62822060c621124e21ec2118433024a218205ac4230866049405a885f0162282205ac02d000902c61b5888b050500066b2878b000204ec212851e81370234080834b0af501666b2835506520ef42f783b100b102563a78312810f081c0af8125006501661698332805b00b402c8a0880ef26c400a4063909a091c49e402d805a2594503402d92ca00b41b5885e805b00cc031808d09620a9c19e80cb01e6035c0688317062a00b40198063011a12c4153833d019603cc06b80d1062e0fec01984b1140a18b403b827d0896105c4ff804f141606cc07c402d85ea0bf401681ab028e27fc4a586210f8a021c21080f8810f24544ad89c112c501de3b7891480db035c1c6406390f6218202cc88710bd00161a08059141600cc015851f038e12b4030865304ae09b413281b113fe1ccc0f085c10ea61d7c504892d0a920f0c43084310d06038c28883f30f8621dc437878f0009016602c862113fd0166019802b09960164503887110c1016628f81c7096202344b4818700b101860e3806080b30884043403d940a0cb40388112806700cc2ac8b7e806715644ff82ff00da0d246948059141219545c9803d18c227fc1a380950b5a304c600811f083624ec6258251049e126c1868577097a05f416a8501130206b40e48d790b3e218443d82370066368c5028a0b1bea018c42f8889032e21844ff862103961214200879900ee02f4132809b10ee193a04dc9ff124e1884367854e80ef27fc31087330ea621dc1b840639bc601e423581210f6e281c6b2849303460cb41de861d0762322c46e89050966068202cca090f6e27fc1a383490aa60254271803d18c234a403685ad1802094424d8c4b049e0c3460984bd02fa26042bb82d50a0218846b2829900b2082c031856500ee06fc093885e80ef016417d806d13fe0d1c04a85ad1802094424d8c4b049e0c3460984bd02fa0d2469489810532154c6fa8a0b007a31842bb82d50a0200cc6d18a051bc60eec03c846b0f0e35e409684d9024201dc20d8605172501de6d181a3077a360c1d888dd03421dcc3f88d91105a217a031cdf51416368c0e581b71bc6217c5c9846b105a042c08f841b1af236441d881a309b214fc0f8405980da27fc1a380950b5a3004128849b1896093c1868c13097a05f41a48d2913020a642a98df51416138c01e8c610aee0b542808da30b9a117c2e181b70606378c0d3885f172611ac444811f083635e40d184d9077a360c09083b111ba06843b987f100ea030431d89b2807b00cc4ff8621069228140c483cd05760bb411080bd141203b42a987a50b9a0c0c50584bf073221ec225811b0f6e13fc5038059007a018c36f8071065a108415b881c80db01b44ff809518020d1c2d68c1302022dfc05081b7141101b64ff8c0104a2025424d83471896054463082370e2a2134504818b016a2e4a019c9ff0c4216144ff83470f6e281c05884bb1bc602346b28c4b18020944127809509360c342bb8da3069234a41478207141637d4235806d04c601dc04d80c3013627fc04a820700da098c27180b1051e378c3db834718963004128824f09360c342d68c130aee368c1a48d290e8a1d1c5bf84bd02fa0b542808d6513020a64505846b1bea28246bc82e91b1e36440f283250065030e44286070b622e4c00c81c10252201416a85011302031c0008d130f15026e4ff8347040e01b413180950136300460989ff0b5a1d145bf80a10caa282204dc9ff012a16b41a38607172608dc08f802480db02c41478a0b08d637d44ff83470f6e281c25d8de3011a35946258c0104a2093c04a849b061a15dc3108da3069234a4430809b03920f3463082370b7a1c5416582d50a0201b41a280c71a26231c000878b109a08ac0c58b7f172616cc144409b8f6e281c1a5820702be27fc0468077013602cc33681e4813727fc1a380770f6e281c1a5812b051e282c1cc80b109760234310872f05b2145411a803d044a05c436f853d125e245432e85fb029a026c0fb406d84a2126c6308715049e0c3411b82cb0b5a304c645806d018600544c082991276068c2f783bd045102ce095870901ea0cea058c9ff0c420be2050cb93023e05fa04ac349140a015450489ff014202540e4862103821cbc0f28670812b09e404a836b10bd02564ff8347046e028460082511896093c2bb80b31bc602541e6885f18c211044458b93023e02946bc82d50a0227fc1a38c4b1802368c1a48d291a261edc1ac80a90271) (q (ReplayFast.packedGroup 6 0x130c13741018c92158408085890bbe27fc6f1858902860442080cda30109022e02e8d1304ca322c01589ff005a00246258a0900b205ac5c9807f0f1604a42e786151802094424d824f066a304c2c384ed04d612b46f18da309ca08842b881ad0a1a048408780c3076203d408083550ace358c324813b018e03741968093011504066d1808481eb27fc6f1858900be037e2ef811080bb282469480df00ba37d206fcde31b4600ac132802d070a03d469488f3140e322c60082511896093c2bb8d1308c212bc5bf82c9061a258422e881101f2169408f8b9305a2173c07081211aca0a6405f8d79110e112c23589ff146209b406f805d1a51037e351836101be221c07c85a902021e4413a80988203214404c40df98c205bc11b84cd0afe0cb430a88d101be0ca4496817501d503e6443885e81eb34a402e8a0a817b09946458c4b0ffa005435d809880bb27fc4a4891b0fda1354504405993fe094c50580591a52252402e884080b3094c132802b141205ac02c802b095a194a02ccde31b4603d46008b9318960944127811f0ab22dfc1d189ff060e0c7c64585771a26118416884c71aca173c14c809b024237cc6bc878b01f21a8c07586971bc6368c07a802b180209940168385141205ac5c98c4b04a2093c08f855916fe0e8c4ff8307063e322c2bb8d1308c20b442638d650b9e0a6404d812104a637cc07c86a30f1624b41a084ad043a0bec6bc826b04da03ac0ba853302ee01641a08a0b13fe08842f485a708ea1e5c09285c90a31016605e802b180209940168385141205ac5c981030ab226fc07a8d65095a08746898c8b04d6312c6d18c61002a0d9426480dd00b2111a05ec3650992037405e805681d7368c13080ea81f30994645802b141205ac08f8b930ab22dfc60089bf05a2344c3c58de31b4603d46258251049e0e8c4ff8307063e15dc23084c71aca173c14c809b02420d041298a0b1af212b47028e07014623f43b1835104c2091c49a83b105c6192400a805f044103d61298a0b13fe050a079cc4b04aa090c28540f186d6209a072c3e907ca092c28286290a31033e0728a08818b0314067827c81d70ec4059805680ff01fc4ff40df852e14e4075405f925a1fb433e4059989618cc0da402d93fe017c02c802d1415017e000805f06c6282202fc05f01bd03a66458c4b012218e4428859d063626fa072c5871285038e0b384b681c328246bc80b481bf08540aa892d13fd0376410882b047a28c415840db895a043c0f740d784f2083422740d58b4a00ca02fc0010b4e2592022cd6301bd00b6000802d12ca169c2d4855101b627fa016ca0901ae27fc022802d06b2000406a802b01a2156415f8b7f1726047c06e84ad06fe09940e784d300be04640dc84ca81bb322c168404586b2000406a802b095a312c1bf80d10ab20afc5bf8b9308c6093c2f8830d09322584645826509a6017c08c81b9099500b668980d713fe011469488c70f1628241ac8df5125a035422d8de30002161c6bc802b095a312c6d1837f08d63004128824f0ada00b43fe8559057e25945bf89bf017e0b242b4866508ba096c090831311ba0ec43a585e704aa358c21281c705ce132c0448642805b368c68988c7000228242c38d790056312c128824f0ada0b742ca830d0cca117412d81210f1600b418988dd07621d2c2f382551ac604ec21282470ab20afc5bf811f172618346458265039e0a6c3c040d79bc600044388d131412161c6bc802b1896368c2358c130aea172c17b830d0cca191431b88611a522e4c08f85590c5a169c2d48b7f069e0ad46fa89ff0b5a05f422e88c701ae00ac625818e81af1e2c016825b02420c4c46e83b10e96095409d8425014e099403040d5800228143228a08808b00043228a08805b11742e7878b0a16160c0224005805a0012068c36b1321030e6bc874a814f304c2b840979412029c50584f1018627fc0fc8a05006a281c04684ad038e194c4e2879b110e0104304809704ea0cdc315832d017e03a404c40c3895e2812053c0a7141227fc5028369110e282c42f85a90a0a07b2053ca05006a030c5038a09110e35e42588d6518c237cc50581c7046e13c46458da31896349c09b8135025e1ebc35b8b9316fe047c2b785f101aa093c275809112c2260409f809b0afa0d346f1865302423004466857f11a224ec05383b111ba1aa403e828500ae09ec3258e051c0e198c47e8350818707e450440c184aa0dda05ec25506ee0ec201aca09140a00ac1eb8877006902d62c785810b0e0a2a053cd270c1e24ec1bb40358c5a021c44a83390472066c19c83d710de00d204dcd651af2136204ac6a312f20a7c0f98de303190246630809080d712f416389b080c71c540314001800228144ff83d280b3021c06d404582420252000c0b5038e300412889ff008a312c1278a070e2e282c49680b50ab22dfc164830d1b46186448a80590ce21984053846b1bea0f4c69485ad097602346f1809b029a095c03582c519160aa4000409b93fe1c5c022892d0aaa0e645048619122a0fec266808d0bee0b04136829711be02f405f809a80030cd44b080e11302344c00040bd8162039205ac9ff125a021c2aa4059816a27fc4968619122a25044a8871707a6368c2ac818116fe300412889ff008a312c127849b061a304c6fa8a0b1a5216b42b68d651726) (ReplayFast.packedGroup 6 0xec44ff86150b4e16a45048001059e154412c8895026e102c11b88d10c92014432589790d5209ec3318d8f1b22215c42c884f0f32023a01fc64d127500de06484d8805f349c5028d130afa1e2c0604027825604d42d38390801b00042038a0a800327fc2ac8b7f08c600ac625824f0aee00b40068d130002358c503802f1bc6368c504858711e6281469480090f16304c11d85ad061a19940138183063e11740b380e3019e04841d88037010a24d4212813b00c100de0008a071bc616240a180de804f009c148400d801a2824013c88b00022644503400d8002281c015802d001a28140048c130b5a15645bf8c01014100360008a0711e62822000c08d0002009c0068a0511e62822013c02f0056074c083400d80022824479802d005600340b580bb009e0b84013844b01a2036a013c0010286282a006c2eb001a023405c815a801b000401682eb035616bc1c0814314150006504800d0b36169401581c7005e02340ff8001095a009c15180bf01de0d7403984e709da2394180807b041a081423b8a0b012e220422185af01b21014310832e804f00342cd8b7f08c6169410f85c70aee00ac625830d038e30040e8831f05aa023401788e5095a20140ff811f172600046b28de31b460c5418b82eb1af20f1c689819908ba165c09080271b061fc4119852711fe322c16881670e960ec42c483df0222017a013c317062a00040138c8b0a4d009e00685a50b3600ac046802f1a26239417583c700023004256880503fe047c5c98b7f017e0e146b28c4b05a20d5401384ed09e2139c053804d046e23442bf8c61045e12d410783a109be0a9c08e80f70bfe0f02013c02b05a20d546008c4b043a009c2bf88d1046d009e1088c60801b071c01584ad001a00dc3a2802f011a239443086d9104603bc15283fc801b00ac000808d005e12b418a8317007e122401388e5100a0bac420885f001a28141b585af07fa013c28481b1085607a201fc1c7062a00dc3a28001070a00ac046802f095a2394402828d1082217c502836b07fa013c430834b0a8e0cb403880c501a609f201bc0010056023401784ad007e07dc472814d1802094401b803f0056023401784ad03fe000402c802b011a00bc01f88e5095a07dc0a6805680b30a8c504816b10be0dac4438a0500aa035a01bcc130936185402c831705d600344208a050b5e013c01b892d02f50166017802b011a12b40fb814d0a921a0c60082511896093c2bb8d13061a19942d6880503fe00041c28d651bc6368c1af80730546322c27684e702122584419882f08ba2e4c04889b1045e0c042e78167002a091402c8df3012e28246bc80e10652048435180ea80b3381420183a70f2a13d202bc315011a00bc49686210bea0d2c1fe82e4807f07240e78866805f00bc0e3403b9a260ca41aa85671aca0024142402f84ca322c015805d1726047c01782d100b22dfa017c03b1a4e344c1328c8b0056312c6008251049e01745c98103061a2584463802f050a15dc2308a050afa1a344ff8de31b461e2c3078567141223cc3178d650136166419885890bbe04441a0892d129224743f680f8805f00ac2568653005e016401589ff04da099441986150d0615242e48c8b0d2e00ec5028c01189626fc00a88410132049437186e1070500be132802d005630044ff8c8b04da312c2d6803f005e20cc2b88b9309ca01da01fc02b13fe16b401d8d2704ca322c60082511896093c2bb8d1308c228142be868d005a0e1413684ad1bc6368c10e8a091af20bec44388f306a221a46b288790b2e2dfc09082c9061a258422b874b0762015c01f839501fd017601d87af1409016601d8a05095e282202bca09140a2564124402f941200ac4ff826d04ca20cc30a85ad007628146008c8b189612bc44389bf002a02f43ab8221024a00bc3c8886908ca21bc43b87bf0f7a0dd42a7843b00d100ee504816b04ca27fc06180dd1b4600ec03f8a071aca01746898265191600ac4ff8c0100b228240458961118e01bc4d483bd0762378c01682511896093c2bb846108ba03840908d791b06015c32484ad021e13b4134826b04da166c0538055068224b403387f101e903763108836818700ec02b8265191600ac6008c4b1a260174630823700de192446880c302d62822061cb93023e15fc2ac8b7e807701fc6b28a0900ba0994689802b1802322c62580c31a2600ac60089ff04ca322c2568c4b007618844ff403b8a3a08845bf80bf0b4a0b2446686390f16068c49a80a7021e00ec06340c380de24d43c58091020605ac5c9406f805612b4087807f140e00b402c84ed04d6030a033c067032606641a88a17061604640dd806f02e9015e03f8d65140e282402e802d00b213b4015826b095a043c061802b046e344c1328c8b1802022c4b088c704a2312c127857708c209b434680570f1622dc1a0855916fe0b240e880910eb20aa202bcd791b460cc401684ed04d209ac6f189a901c2189c0908589083a0b8c2ef8d8f00ce0af402b8df306021c6419186468187031c06e83530b81022e0158c4b04a2093c186810302d62e4a03fca0900ba344c0158c4b180209441278265005a27fc6458de31b4600242c3816b1826126c19a8b930b5a26c403f81290b9e1e2c0458c61002a03cc28680c302420ec4080802b095a022c0878059005a13b413580c701ba))) (q (ReplayFast.packedGroup 6 0x18d44ff85ad180226c42b482d5098e378c6bc8a091aca008401a80fb04fe029c5058df506a21d8c2d1846b1b46165c4d481210e96344c1d8832911ba02cc004400d9896106c2d18299013600340178123017100be505846b00022e4c0018c13023e30044ff85ad16fe0ab46f18237141235945028d291276068c00a82d3003a2414645853b06f500766bc8d831bea378c504822711ba02043b98da300e900364ff80ba80131dcc0404003800209e400e8003005a097400684550012281c04684bb005e012c006802f0012281c25d89ff011a0154016845504ba007402381b1008600e46f9803d001a0024503808d097627fc02380431be6058400e802d06fa11540178195099e13140d88a0900e2030c02a8279017e16a42d38125069a1e5c2ae810507d500f628980c90d4e00f2025ca0b00f205841be853d0a3e06c40dc83e30296194c26284cf057207d4184821907fa09ac04e890e808f282403880030296194c36581c90382019c09285b080872824038800d005e00245038055005a115400e81b1054e00e40218de300e6004c029812510f6144c03687ce808734a400e8a09033235e468980571726000c0048c01014a231c6b2800d005e031c4d4874b1b460ec446e8d7900123594689805718c2000c62582370af22e4c2b7824f0882199460080a508ba007450481990b2e368c090800d04f2047c060855900b611ec0548b7f0e56031c47f878b0afe322c040893511a2013c3b94039940e0a9c50480c3110e01043cd823e805f015413c809308f60312004c00d005a00244ff400d941228144798a071af2344c693800300ae08dc6258b930ade093c2208c6114122814120821f0e2a0b2c4638c01137e0034017878b008215f42bc86650d1a02d44438397005a368c1d8853f007228241eb82810006281c25d808d0082221c00e807100ee024402f833703921c7439487c102c6147c16b4039941637d4226816106fa11ac01c8191191601f404a40399416281c15383ef0f9e032c1f1401d807200745058a090f36221c06186050e06046413c84f880732824502804b003a282c06180710c0a09e408c80c1017e02b4092401d800200b412e801d0036046402380c906d600e450489ff024602e201cca050a26195c05f859b01a2097450285af089a00e402181c505722072068c0cd01cd02e61b480b88193282401684db017e0ff442f8887022d015e0268097010e015a02fc5a90b4e017a062c513089d023e16d808e8003000406a40c380020dca019c001006503060008032817b000401940af800202ba012c0010049021e0008086812b000404a40bb80020bfa05cc00101f902ae00082228147000411640a18002086a04bc0010311024600081e6811f000431e408b80021212044c00108bd020e000815c810300040d0407f80020b0a03dc001061d01de00081a480e700040e14071800205ca037c00101d901a6000815080cf00041004065800206a2031c0010ac90186000828680bf0004159405d80020aaa02dc0010aa50166000805a80af00042e6405380020a52028c0010105013600083cc808b00040f5403b80020752018c001037d00ae00084e0805300040a940278672000200bc045140d00566bc80268023143404d400d9896318411b8062800f344c01d847d0acd00160de8270800328240b5802d000e01ec0088017001a001469489ff000200540918030802f322c6008b93020627fc2d6802b189618cc04882ef137d00360068015000227fc00b81230061005e0038a0b002e282c0168007038e0c1421b8148802f00b450281c70996128418a830500f616bc30d83fd086e1422006c4070001001600680511a261e2c00b8d65005224d46d18a09000e00b40158d7918963004128824f1726040c186807b0022322c4b08167004e0ec42bb866508ba026c29f811f038e005400089ff126e18542d682ef16fe101c0028a0b1bea125c2d484cb060a01342a882590856157c37c8c1302c20d6a028c007002e35940e3816f1412066401581c7005a132c2508315060a0e3c6bc807b096200044ff89370ab2101c002842b065602fc04480648053001c016802b011a12c40e38015000227fc49b86151a7e2084415813b084a04f42be851f140a25a4055825703b609b41588179062210c4047800d09821d8c3dd81e1071e112c029815901460392013c377076a1d2a00bca0911e628144ff8001126e21c43c282730056001c25881c7002a18540168559028625940688551141602fc24b860b00520c9c26583050506022421a816d01460762003c015000227fc49b86151412281c12f88710f0a09cc4c8855109ba222444188950f3223840b2836d06de11b413b85290ea6001c2e8840b011d00560008015080e282a008c5270022005a00ac5a7002a101c00040159bea005443c8860802b28242d3885f110e2814016844b071e132c6948d1313fe00ac6258c0104a2093c09a813102662e4c081830d0b5a26fc0be88c70aee199422e8b7f038e08dc08f812b0c2a368c02884b106ce0bc40b48d791916009c074801518c205bc3c581ad018e17bc0608649076214fc2b38d8300ea25e4354827b000a10d421b808101e2304c13c83f680a3169c4b28a06809f1924028404d9b4600ac625859b16fe118c12785a5043e0c344b08d131726047c1688167077a) (q (ReplayFast.packedGroup 5 0x28240018c13000a312c00582f7180209444ff85ad094a0c34035817d05aa063c26385a5023e2e4c2cd8b7f0b4e16a40038c8b0e56002405180970851002664580010b4600fc1338011019e378c6d181210e56282c6fa85a70b5200041d880a311ba0bec04b808303820c6400c8009005a282c1be8da30b3602fc22580790c86005c0c880b1019900263228a04800f000c60980051896002c17b8c0104a227fc2d684a5061a01ac0be82d5031e131c2d2859b000206142d1803f04ce004400380cf0001001e00280011b4637d46f183b1141611ac09088dd01021dcc0018c4b031e27fc2d68c010b3616946098185007e021c002800100d208dc630800313fe16b4600859b0b4a304c0c2802d023e2e4c5bf8da31896063c0038084800b00040438342800328244ff8009000202ac46988d5000900060068003182600045c986310b9618d44ff85ad180226c42b48a0900120c8409482d5046e047c01284c71896060c0378c611af218546b28df5001e00cc493807f0b361cac38e8d291b462dfc0538c8b02f226040ce80371276068c4828351002a360c325822700ea198c29f808e800b02ac018803b011601cc02282a100f61854009805d024a14cc26b8004801f282c006800113fe00240ee801b0756003c0168a0b06fa00cc03f80bf140a01e43ba832d042e084c440400f8012006c1d58a0b03ba00b41be800d000227fc1908a0709760234007826d0d8207ec019807f017e281403c81d90eea0124196820904060452007c009003628244ff8615140e07340078265068a02f41d58a0b03ba00b41be808d0b3616a42d3805100c6233c1c48297046a103c02081d91409006e4ff80090642281c25d808d0d96003c13281c107fd003e30a85b10e6e16a42d3805100c6233c46a85f70cb22472006c9ff141200241908a070976023401685bd03920eec039808905f61e1c03f8a04801328244ff8615140e12ec0468009029608c400680c300e203ec2de80a1039209340338124801b281c25d89ff011a00240a586cb0c2a00b4505837d07e202dc2a4800d006a009c36a800e801b28245038003005a282c1be84bb13fe0234004814b0d96078c0eb8d791aca304c0008b930c62172c31a85ad180226c42b48d130cca08dc30a83f1016e007c00d86df125e153c29c8b7f0a1e0b2c22e85971bc6047c0118309001a01341ab8099013d003663082ad02ce1d2c16988ff189616f420d81c106aa322c166801c801300240438068801300242cd80bc8013000c6098001172618c42e5863513fe16b460089b10ad20abc16a8c611412047c6b28b7f055a131c0068003182600045c986310b96) (ReplayFast.packedGroup 1 0x5e80010006169c2d4805900a200ac032877f0052018414e8a0910622642001c9ff015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800800000000000000000200440100000a01000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800800000000000000000200440100000a01000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800800000000000000000200440100000a01000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 55, 76, 86, 90, 101, 175, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800800000000000000000200440100000a01000a0000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

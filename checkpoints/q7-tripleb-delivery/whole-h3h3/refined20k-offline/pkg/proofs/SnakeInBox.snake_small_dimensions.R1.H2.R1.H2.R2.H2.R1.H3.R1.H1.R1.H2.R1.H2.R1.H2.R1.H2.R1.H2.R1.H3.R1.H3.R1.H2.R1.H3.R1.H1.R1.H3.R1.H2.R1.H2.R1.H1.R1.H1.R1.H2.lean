import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11318d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1131c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1be36c6b8d3)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1131ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x18e31461883)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x17a2844e81d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a625c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x73066)) (.fork (leaf 0x1be2844f88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x114195) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e879) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1be17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4561234)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c23817) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6d05a)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xde1b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x10c163) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3703005c8b61682a04c038)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0x105603262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ca38c52865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d83d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x103163) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d459835)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x16629c51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x115195) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x1021e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043e841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10aa13) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c668cb)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439853) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x16625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1131a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x16a2cc52835)) (.fork (leaf 0x105159) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11a804)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61cc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1141b9)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d459895)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043c861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4f01e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1cb)) (.fork (leaf 0xf21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f459142c589ca2e2427342c3914221aa160c93702810afe0b285ec85731e2c59342b7850a2c8a159c59716550ac658e89bb0dca1c5a157cb21032a15640ce4263864e098a154c14b103e1df43bc42a59656207c151cad3156d0a7e591828d05010a7620d84170285078e0f18b2085272af4595428f9656207c5e8814113da2afa144caed165509e638d8b1c84e311fc137c5d30b25099e4b8826684d726cc4d68b3684d304a44a5826792ea0512132c71f1639098e192813e84bf2c843f68bc70fcd093e2ea80a1045109365bd8842849717542c94249919e295450742478b2609161da83b3027d090e1198b73045d04a64a38129129509061c08387028508ae7e28fd48347068c703422383463812110c1a31c05087e0d18e00841f068c6ff416982d2348a106c1691a41082e0b48d1e841305a468e420782d2346a0b7c16f1a2908160b78d12840705bc68841fb82de343a0fcc16f1a1905de0bb8cf883e305dc67b41ed82ee33d20f5c17719e507a60bb8cf083c3002c67441dd833632420ecc19b191d07360cd8c8c8397066c64541c981da31ba0c0c18118bd070e0c08c5c8317062c628419f8316313a0b8cc41033e05c461941bf833e30ba0bfcb1502fd06d64db8b248367234c59341b1864214da0d7c78f0fd506b62ab830506e506ae3f787830f9506a63af8761166d069e0a48697124a1a320d2ce1b060e38720d1cdfb000237f20cec1e11641065e1ac803f06c105f63e58bad0f9105ee63386a318d105de676814b19dd05be6848d0b033105b66928d2702d706fc3d48b2082d3345c0a78d1881df336466b8cab16d632b2005c00b19a63302005c1a301de066c6498179190a065c63a818118ca05b40b5816f02ee05ec0b4800b1fa63f445fa400b8016300a0b4c169182105ee0bd8c1a82ef05dc614416f82de30e20b5c16b189105b60be8c5681df066c0bc80ed0302062c6538ca9192e32446408c8318f231c462f8c51033a05c40b68c31186630b461080ef183d06766208c3d0339068e0cd817901da32f465f8cab195a06846518c91190631bc6338b5518d106866568cab192a2d9464b419f833e30740a38c1e833f05b4610419d8e622c7a0cdcc87029a32220bcc0ed032e31ca076c19b033a05e40b8816d1886311461e8c31186630b461080ed183d06760c58c52833706046304197832e062c0be8c54832f0604631418b9896000c626418198b2052462d417d82d605e4623416b82de05ac61b416f82ee05bc613417782f605dc60c417b82f605f47e88fcf17e505f60058c0082f705a4607417982d605c461a416b82de05ac612416f82ee05bc60b417782ee05e47e78fcd17e105e60058bfe82ef05a4606417182d605b4611416b82de05ac60a416f82de05c47e68fcb17dd05c60058bfc82df05a4605416d82d6304c0b6816f1f923f1c5f5416f80162fe20b6c169180d05ae0b5816d1f963f245f6416d80162fea0b5cc0902d32c64602400b962a2fda004c0091756002a0b3c0091752002a0b2c009174e002a0b1c009174a002a0a8c0091732002a003c00916fe002a002c005168e001a0a7c005168a001a0a6c0051686001a001c0051682001a000c001167e000a0a5c001167a000a0a4c0011676000a0a3c0011672000a0a2cb1b162e2cca0a1cb19162a2cc20a0cb1716362cba09fcb1516322cb209ec00b1626002209dc00b161e002209cc00b160a002209bcaff001504d657e800a82672be4005413195e2002a097ca99001504b647a8006825723bc003412991da001a093c8bd00050496459800282471e7c00341218f36001a08fc799000d04763bb800282371dc400141198d9a001a08bc6c9000d0456362800682271b0c00341118d7e001a087c6bd000d0436343800281fb1a0c00140fb8cf6001a07cc671000d03de323800281eb191400140f38c86000a078c641000503be31f800281db18f400140eb800e18e400240e7800e18dc00240e5800e18d400240e3800e18cc00240e1800e18c400240df800618b400040dd800618a400040db8006189c00040d78006189400040d58012185c00540d38012185400540d18012184c00540cf8012184400540cd8c160022065c5eb001103262b98008818715b400440c188ce002205fc465001102f623080088173117400440b78636001205ac319000902ce18b800481630c5400240af86260012056c311000902ae187800481530c3400240a786160012051c3090009027e1698000813b0b3400440998592002204bc2c7001102461628008811f0b0400440818366001203dc1af000901d60d6800480e706a40024071834e0012037c1a3000901b60b8800080d705bc000406982da0002033c16b000101960b4800080c702e40024061816e001202fc0b500090176059800480b702c40024059815e001202bc0ad00090156055800480a302a4002404f814e0012025c075000101260398000808b01b4002404380d6001201fc067000900ce031800480630184002402f80be0012016c05d000900ae02d8004805300bc000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x15de4358b228177053405d45758fce2c822b9c7ed164115c62cd8b2a8adf164c595456d8fd62c822b5c001117d15a65078b268acf059c3044105820a2c722b2c7171639155638a8b1c8a9721b4591454990d22c8a2a1c14d0da10b7600082dc8a83000c33f453f93522c9229dc9a1164911ae0a5817282a305442354535829e1e82294c14900ed03fe07f8b1c8203040458e410382062c72083c107163900d60a380348a47269c592431d800a0c720b1c1630ae90b3e0a58778800f001c1674521933e2c92289ca11164d14465098b268a1f2854593450d82ce2bea285cabd165514260048b028a0f2ad459544fd94162c9a27acabf165513ce55d8b2a89e32adc59544ef8b2a2caa276c28116450a0e1418b2289bb1d1c58f44db82921a3226bc74b163d134e3a08b1e899f1d2458f44c78e862c7a262c745163d130e4358b228983219c59141ed8012183a0e6c4f709fa2cd20c5c1ed039a338467180ef163e33046638cb1031612fe64a8c970dee2c920e6c1cd198112f66e888851b9d12ee5918869179a21b2194c329065604fa0bcc5dd032a05e225ccb25133e2f6c1e54499964a126429944b79aae1fdc6ac42c7858e2c9a25ac0090bf2183a0d7cb210fde06ba259cb2104be047c3f9814488fb11f461f41cd839a332a238c4711f3112c62388f9682f705ec635446988d231ea257c5610aa62cd2256c8d1129d12ae73683891cdd12a675e89771d7d049659289a1024a251a253cb211142199c3f644a59bc207646ef44a39b66363c6cb44a1930a2cda24fc8a110cd127600083a708c9126e379886689330cb44cf4497860a13a224ac36116920d72249c06700ca0672248c559091d079e0f38b20891f14d45c6852c88732c9413583ca84df09bc59543958d421a94084cb1d02122d2408242ad8bba08a20f0c237046107660ec88a9163d07661568b228393164c59541a185720da20cdc66d06f105e62b1843882ef051c324416f924a24840a041698832105459a40ed9cda0e5473740d9964a268c5ee899e8017123c248816902de0604683817703b2072400580ed02f2066c6748ceb0342078464b8c9519b2335c6338c6901b21bfc58e41e198de320c0f08c9719b231e43918b1e83c3324463f8c8f194a32e46608cce8393072464f81e101de32d20ecc1e101de076465c8cd1001633aa248c16d1a61123e6998d4083e305b4697418183e2123c0e68cd10302076465d448f99ce07346658cc0839b060465b8cb50342062e0b88c9a830305c40e48ca082e3073424784910302062c23e8170892305ec636448f88d231f223ec47d163e30f43368c3a88fb2c8461e8053187511ee6f680071bdd11e671480051c5511de71b832d1c7111d677b84511df111ce5938f6915023daa238cf9508663e4a237cfb502ce3eda0eecfbd00123efa0ecc1c9194a07742348179190107260ec846f02f60722237c46918fd05ee633817b163a022c634416d9a4a05b459187af1a4d11b604189b5163911a663b80a518f10a466e782911ba1119e327871688cb0bfc19482dc88c72cac491840488c319543e6445f8f1e1fa222ec72704f1116e0cc80a5045111667a684fb1e9d115e5938a1117ae284a1d2cb1f022604643a1411f96420d9408f87e687370e941cd814288ab17742258453878a113e04d8142889706341e344499d7a263475f41b18aae06c2219c433164d110e2cc8b2a887f2c7c37988a10e8110ee20380a9081910e618284de82d705ac3d78b22886f21ac5914435924e2c92219cad10b622caa212cb1f0e8a0444210c7510289107611b8239047a050c1cb83991669101656689df157d100e5668b2687fb14f42a28b3487ef1c7458e43ef8b6a08f410a43998a7a0e641b043ed847205d410c43e9818a031c09f43e5891a122c09f43e188a20df21eec8d11362248c566894687b3252c5eb894c82232c7c3a281110e810f56120835a87a3283459343cb934a2c921e3c23904610f16114822f00e20eee11d8142877322044428b1d0882022408043b18ed61db459b437f94ae294c5288a55028a1d943b38b3686e33d3452c8f4e86df26244c7814486db26244c2898f028a1ffc59b436984262d4410b4367865a14ca1b2c7e316410d562ea859c86a71a5438b43519022205c59b42c192720b02176c5fb05da2204591434d8bf62c9459186e511021e94452886a869723e40a04345964a24dc1a243479f3617847ce434591f2268219bcb2311020cda1a0c7eb17661fa219dc5570a650cde59187a50dae228443541e596e2079218bc9d1062d0cd66ae8d6e8667368c11f8da4866311fc2ab852c865f03f408d8140863709fc59143198f561dfc3bc431791562c0a18acf7d02c63dfa189cebd083a3afa188c3a90b2d0c3e7488ea4861b3c140a88f0685ef3e7c17b430b88fe164a184cb230dca21b2176c5fb16461b5c3d282c285d71c0c38282ed05d50b5e16b8fa885ef0b5c7d342f594a6294459b42f38db21c62154c7a30f220aa2178cae915c62cda177c74705db2ecc3a442eb8e061c143a342e78da61a32172c78502890b862ae837885b716bc2cc42d98fe21fd459b42d79f4605947d242d385a62c7a16ac82510460502168c93505a10b4e3a08bbb0e850b464998140859b1f8c5e487e485971f145e487c285932b945758b36858f23445668a0c84fb)) (q (ReplayFast.packedGroup 6 0x3b2a343c0790a511a167658ede8d0738240d98e0a8d0306f413e467f8aae14da33ec7a30f4e050233dcd831b2d19e62ac86708cef1acc26d4675963a270c32d8673963a1a8444885648ce306f4296466f837a1574296428b96460a2c14d84ec8caf220432b46658d3e1702330cb270f122a04288465f935e26f417a405b80be016c083465d845a2dc4117465990f6195e3d28872826304c459b4653965617540e4445d82c2057c59a42e7963a1a5422e82e68ca313045e5854a8c9b19440bb4649847206240f24647814a134a289cb27166e0bd453b85128c8b0a9c14346438f5a1eac0a046419642097c3fa87f105e118fe32981768c7b08ec31dc09b045918e634b8ae10b8323442e04637963a1a743a782788c6b1bcc58e89b50d3a1d3c44082788257144409583d08c6727844f181408c63231c2b5462f82e604fa316ca5514ae0512315cacf09e1023604682338d462c720f2c23116be08ca0f1cb2103ca078a314c2a1056a2cd2313c89d10ee15da312c0a50d66102a311c2e305b90b6e16d8b2a8c432cac2ea856e8c3f01f4080461d831e11aa244c489090e04fa1e3c0a100fa0f1a30dc039038200d22ffc9e713d205022efcecb1d9a0c4c7588e951d3917064d889468b7f17740c984de8b7b3ca47a145b99e523cf210fcf191dda087a2dbcec31dad070e0e18eb28b6b3a6475945b39d323ab22d8ce731d1116b60d28e5c8b57392472e447b9c92398a23bc47b08ed16a66d48dbe8b4b36a46e241f983f2364a2d0cd7f1b25167e6bf8d9883d307a46b7459b9a6e353a03fc07f1a91129669b8d4888eb11cc2e08f3e88e711d423985bf1e3511d623a8f2a88e711cc10f85bd1ddd11ce10785b91db1083e0fd85b71d8907ee0e185b51d5d070e0e185b31d35070e0e185b11d15070e0e185ad1ce9070e0d284a51cbd06960d281c303f6083c70841a5834a392a0e1c471038616ac6eb447188de16a46e0446f840e16946d5420783f216846ca41f983f2167c6c041f983d2166c6b841e982da081c6af416d80fe07e46a5407f83d205b469c40778292031403f80768633052c4f4882306310af62ff82bc82e305c42ef419f82e2331c0cf847319bd07a60b881e908de332218ac31508e1172e2e584708baf0c542eb46198b96175a30bcf4b1eb518567a48f5a8c273d2c7ac46119e923d62307cf211e6d18367908f348c173b8c11146099d763b42303ceb91da1181675d8ece8c073ae476746019d223a9a2fece691cfd17c67358e808bdb082c72a447988f2395a0d1cdcb034517ae6e681a28bd336846da45e79b3e36d22f2cda11b6d178e6bb8d8a8017002c6b445df998e07a20b8c5df02e232722efcc99196507767d681dc841b3eac0ee42059f5a3ec20f8cfab1f6106060c08d52837f06046a8400b8302002c6aa418b837e34ea0c0c5df03e20834102818b030234122efc1bf1a7d17660df8d3c83bb3ebc0ee42d79f420b5a238cf9108e1175e7c7847089633e3425845cf9f1612c218acf670629172e7b2831488fb3d8c23e45c99ec211f2234cf5f08d1170679384758b7e3c5a111cef5044508867798220861b3bc418684751dfd0c361868f0c8b7f16f42df8eeb08ea3bea2dfc30d1e1116f676a85b99d8216de75585b59d2e16ce74385b19ce216b672d84a5834a391a105ce17041511e670c820a8413385410442039c26080a23bce0f03f50696107847708f238340d28e1e88f311e4716447788ee38ea0d1cddd034507ae6ed81ea839737640e5447b9baa070a107c5ab041e11ec6e984a51bc511ee23d8df08b5736f42d4cda70b4b36442d0cd7d0b3f35b42cdcd5b040f351c0fcc16d1a6907a666e819e82db11cc0b6820703f233fc66d81e882db05b46944473998a11be64c8cae82f730b40bd422b985605ea0eec22b03ba11bc7dd41dd83ba3f0a115c22b08e611bc7dc447383ba3f0218ac3151ef611cc7b84315862a3e1223ec47d1ef211cc7b7447d862a3e0a234c4691eee11cc7b64469862a3e02111c22308ea3c0a111c30d1e21088611084751e0108861868f0e843f087c23a8efc843f0c34785420b8416087c0d28e26843f11e471a420b88ee390a104c20904160694712420b88f238ca104c4771c81080e1018209034a388a104c4791c61080e23b8e3e83f707ec10181a51c41080e23c8e2e83f711dc71e41a3834607ec2528dea83f711ec6fc41eb844607ac2528de883d711ec6fb41cb8442072c2528de6839711ec6fa41c3843e070c2528de4838711ec6f941bf837e082c0c58d03040506fe0b68d2c833f067c10481fb03d634020cfc16d1a5505ee0e5846902f6070c0cf81bf08f9166632e803d1639165e7b9855f1ee9165677481b51dcd107611d841c86db26341b64247965617441234593965617541234173829606e40c7817289433af475f84490941117e59087ef08bd162e0a4807d00ed126e59188a1093516262e8849688cb000423244618fe61182201c2e30366100c4a444058292028403b43c7829201da1d8c40516550dfe0c483c686a7294452983b106fd0bae1758b1e862f2c7436e83528013002418b42e782920b9a1dbc00916050aee0ec82ba84972cac1db824a850b2c8c146828484e309c45954587881a2e242074265963a1c645da82648af32c944d08bc113510a06591831b16ea0a02154c9ef0551) (q (ReplayFast.packedGroup 6 0x17fc59289230296148429d856b08a226dc4da89b1163a10540dc852b0a4e2c843b9830707c2023c1204415882a0ae406e80df0e422a04190833a882b037406f85ff08d6106428e851715020f443b381a100e20c1c20a441988d60c84046818704251056120837c87ab2c842ac875e852b26dc01d816884271da40b4c32107a9056659285fb16461bcc58f408f82ea08e41b4408d815e02cc24a4075964a17ec59180750de62c7a03ac08f0a4e02342fd8b230afa163403a808f011a17bc2fa8159082a106459285fb164617bc2fa858d0b0a220458f82ed0eda2c84032855102d218a40f04159963a110401d81590a9e05a203ac213053a2c8c3b2846b00ea19440ec81e484272074109829c82b32c740ac829501fd023e047808d0bf615f42c683210ee1084e0ba846b00e2084a3bcca21142d1dde59286e5137614ea318c8f90c611dd60b585328ee32c9459187710a6606e40338b210ee60844442876d163d1dce591881d10f612ea3b8cb23164a1bcc58f46b78532084204cc03b06b5023e0468b250bf62c8c2f785f50afa16342c2851f0a2e02643b8808f0d6e19443798b1e8ee3105420c83fc8d6f1dbc04e86b68edf07640f388a1163d023e40e81e1046e023c10a43c9910a220407f803b16390266032809900ca2c94591881d10f60f2204cc2130422026429e81688edb2c8c0b98b210ed71e9416147698076050a360cb27028217fc36047679646207443d84bb0ec22c823b2c18705391d860328172811b023428f853d0326022458e85ef0bea16342c2846b03fe08c41a68b21054205a23afcb2103b2064c0c881e709be00bc054814287930f2425d817316410f2659186f3163d0ac63798b1e811b17ec59183c90dce2c8c0468b2501122c7432d82b0879f00bc0f343c9964a17ec2be858d0b0a0c841e483cf06c2065c05981430ebe022458e475f96461b943b0881d02ea05cc11c81871642085c23587b50d6e1d7a3b0cb231102152425d816b030a2c823afc885098506160ba818508d50b4657682d1158119de37686768207040402c81028d5f2c8444f86ae837f06fc2ec8181096e3592210c74f08411d6e108807504291d6617483608c470e9c1818622816f02dc0a14659914219623aaca81064214c23a9c5fb09e11b560778cc08d6f0764118435786ae2e341af42c38de60b0a2e5c14f0289165e35b8948837f08ac0df45958b2e172a23ac5950daa05ec341822b08e9182e2ca860a843f1b542ca821e88d3165c234447384561b542ca817b0d0611cc7a1430d8b2a0c322ecc22b0bb111de3418476834b08ac341817b034a398a101c683040511be115817b08de3712104c683041117b634185ec831708ac0c54181845606022d6c17b04561a0c2d641f9845605ec0fc4207845605ec10341fb82f61a0c11581fa80ff05ec115807e88e308ac0bd84708e9b05ec115846f1b7d07a6115817b03d105b6115817b02d903be115817b01dd178e00585e2838708ac341817b038518662cb8618862b165c18a45d78b2e175a23ec59708f917262cb85c88c1f1b54307460d8daa1832110c5950441088e2ca8ee504451d2e36a8f1c8e931b5478f46dd8dba1b840a04747832611aa0ddcb250dda24e429041b7836e06ec09f449f893e2c8a3a2c1c5038e04fa3a1c53316ee14da3a0c3331b611ce658f80e50cce1092230c4610caa1fcc39c473f909621240a2473d8e16054459a41918ab206440ce473b8f9a1ce65e287c68e6f15740e0852c8e6b00e408046b9936a1ae2399c1d9045d1cc66d1825b1b491cbe1c3803b06bd0a06591828d05011cb666c875719ad1ca615c878904311c9e59088a10ae51c8e4ef862d0a211c862ff86db02811c7e59181bd054e0a0a38ecf551eae0dc479d8f408e37233c0a247198c9e22443e247179e9a1b1c7a7471582f608ac0b6833503d212dc6a24713936a1b8c29d470f8a5e2e84298470d86b61c2e1c1838516691c2612082fb06f91c1e044808b128d1c1647d8663936214ea083cb1d02062d4408341778cc6192c0bb4703810608ec10c470196420a9c37fc19503cd1bf615382b68ddf12ac73d46eb9022355a1b6c4ab1ced04be097836c8dd311441b946e79102022458e46db964e2b34368c8c907a1002e1158d330da2002a36acf13090a3c52115ccfb057233f20bdc17b0b3208aa369cfb303b91b460c58180820b014402781048d9f155c29c46cd8de219a431f46cb860a1b262ab84de806f010401b80348d8f29cc53881448d8b26dc2bc46c388a2273c20846c1918e0f4235fc6ed0de2050235ec7530eaa2cda35dc1b30d731a844a346b7976a253a343ca7f0f120b2a1d2cb21009a2c842b181950376067217ec30105b90b361668b20812b0254343410f821e0e92040c4df09ce0bf40408142871f0e3c0a1468196460a9c34046b58fde0512357c7f10ae9043e08a810f098d07d66ab81f51ab11aae6b08d630d5312dc0cfcd45094905c67588ec681df05c4077819e837f35140df8d671a9a34cc0c546a79cee1a967268e608d47355c4068d588d373d345398f4e8067041401981008d333af42168ebe89c7138c5c384e68d273cb47a0436f9d7a0dbc75f41138226043c4a5469182b2050a08bc94f022e251a346cd570ffa3562167c77b059d0e961d2894a8d17336466b815782ae05740a146899d6a) (ReplayFast.packedGroup 6 0x2c7437288810a96076425d8065022606420ffc175028506465908559079e064209bc55909bd03ce5928b230dca22042a581d909762c842a480650296001428181ff14ae0be410980f305820b445608411026e114458f82330795084e3728307125e1044109840a860f2b0457682290822084a119c89d0cbd084e0528451163e108426741ff8ab2139a097cb2516462c743728ab1025e044c03288810976152c5938b2103b2277c2ac819109ce079c281807b005e050a097cb1d15622c9459186e502261d1a055c6fb0df20502054cab1164a17ec591858d01521e9424d8b1e815305cc590407580ea2ac459285fb0b1a161405480ab164a2c8c3d2849b163d02ae59180ab0df61be42ff8b26815702ac4ef8b2681572c8403280671646156427384df00f602ac0a1865103b20f3c24940a980ea17ec59180a903722c843da8ab1164a126c58f40a98b1a1d1a03acb250bf62c8c03a86f3163d01d62fd80a900ea02fc05e8acd164d02fe5918b1d1102052c59282c1164e04bc58e8b25164626d446483cb04f20b5405f412f8d2a23240a040bf86121cac58f408f881a2e142054075817e01d40d980bc80eb02fc05485fb0bde17d42be858d00ea019405f814b164a02a416085fb164616140478b27017a232446882d5028219440ec8229014a136c49e853b065a0904097407580ea0da40cb808f0e8e061e035851f0a56061c5a4824106b9065e5928b2302960b0403a89b1068a0b543a3816b164e152446887070d6d061e235851f06c2065c20e407580ea1dcc23581b91641023e2fd8b230afa16340ac8187011e21ec0ba854902d611aa0acc81d011d02fe5668b26815302a45668b26815317ec59180a9103a0562054c0dd01ae17ec59185ef0bea16142be858d017e17ec2f785f50afa16342c28ab303fe023c5928705064209040978369046e090459280a9079626dc18282410642064c3a385570a3e0df4275835b088e07343b441ff963a037406b8b251646190c440864f098626d413283cb0e562c7a05fc6510c86152410980bf164619440ec806503fe08c205fc0bf03722c8424f8b1e84272c94491870511022c7444281d90422085403281e1047a1c2c190812e82b3037406b8771164502fe2358b230ec22c843d9849f163d02f62b58b2681530c843a3852707c20c12015c5fb164615f42c68159042600ac0548ab1103a2a9c16a823302b22c942fd8b231246084c05482d50e0a2a9c558802b0bde17d42c685850e260cb407b830700ce019415c817511022c9c2b485110482130c0d98a8103b20d84299823103c202f42a780be860f17ec2c6817316420cdc58f4233963a023c59289230e0a0c84120812f0466147c3a342338642023c120812f164a248c046814300760d740b481b3136e1c1c35b876d163d04be15c8b270ad214440d98a81092902a605481590bf61634591865102e62c844508b1e82272c8c0dc8b21110212ea065cb27159a277c2b540bf81962cd2054c02b02b22c942fd858d0b0a04bc4db89b513622c745938acd0152044c0ba8b27159a2c740548b230ca201940338143017e06cc2b589df07aa228458f412f964e0ae4566806500ce2c944918b230a760cb436589df1582144454085330aba2c843d2875e82270c8404640bf832e00ec2928357008a1dba054cb230ca22c9c15c8067150214444ef817507aa228458f402b82b217ec2c6858500562ac40548065164e277c36540a98e8e06e40b58b21093e2c7a015c3210b1a00ac032806b0e8d022e0458232813b1b1c001814280eb1dcc3b08b208057056459289230bf61634183809d08d606e40b58b210ebe00ac2fd8b2502b2163404e846b03722c843b9851f0bde17d42be89b7136a26c458e8369011a032c1a68237028600ec1ad80bf07422cd2015c113164a01d449181590bf62c8c1e584510a76163423581b916421dcc0b585270a3e084c55382d5069a1c1407a82410eca0ddc054814300560d7458f81b311421db44e8894f04be220c3f7812e82272b045668b26813b0c1c1098159164a01d449185fb164617bc2fa858500ce044c5568ae90ca20764114823107d62c7c450889d164202744d989ad05ea2c9a04ec0cb0aba1dbc3b2809d017e1d9a089cb2512462c8c15c8175164e14745668ac1104a0b5432187050226145c3bd8b2512461c145298a51136a2c74046814300061544316477b8a76253c07881b313fe09043e2835d06c222045a48b1c82272c944918705164e294c528851d05722c8c3bd8b23164a248c5938acd14a6294415c80030c5a154429d894f02260f6407880f513fe04543e2885109ad1dee0a180af015202cc3b289b7136a0d841af8b1d150200f43e287c910a20f8429080f50aa2131407d862c8ee321ec32185488ecf032459a476587c20f2a2a8cb2512462c8c58f862704d62744453852101ea0442183c58d0b0a1b2a109c1590bf615f42c68585164e0c1c2a8806b0d9617ec59281590b1a15f403a8b27060e15440dc8b210ee6147c196806b11f22b3446480dd01be17fc491834d042615aa1a6c57d0b0a08e40478231069a2c723afcaad093e2c7a2b5c569178a143a2a8c32d159a232406e80df0bfe1052109c51d0b2e253c58e89b7011a084a28ec98f0c5a10660018427028510562ab853315020f4415c8746860f2b3446480dd01be)))) (q (q (ReplayFast.packedGroup 6 0x1d8640f88210281019e22280668ebf2c8415381bd055d18de0f2823908a50fde58e83f7175a18da37acdd10532373a0c0c6f503021d746a64181830235923aecd571ab235145bc8d428dc33a1421a8e828c9b1b84326474b964e1e24468874989fa1d1e5f283d08e7f1d743b181448e73157c296472b89061d1a33fc47f0cfd1c8e0a183af010e016602c8551009e02ea390ca3f1e7509fe13f8b2283232c940b781908e3b1b5c439471b9ea23d04796871380ba1c367638ec909523aa42d9470596460a341f4831a8dfb1fbc3c287ca80a7014c58f46fb919e165a335c66b06ed0fde58e869d0e9e0fda37ccb27159a18b434280cb0f0a1c6a10bc21716ae086237bcb25125e273c29045e58bca363c6cd43ad964e2b3c1e84287875a12e209ac28d050d04c609a81308c1f2c8c0de86fc8c1b0ff4386460b8c16183a111c2230c1d080e111860c8397072c10146f58302359a307c7490c1d1bae3a48f3284170c347618edc84130824341820b1cad1b4e1048e528d9b0824728430d861a1d2a110cee1044112861b788030ffe128235ac6f7163d0a6614c889916391aae37a8b1e88f3038c23c42fd802a0bf2342c723164d19de3908b268cdb11442c68b1e8cc7245c34b86768cbf1e9c366465181c61ce2313c7051649188e3138b228c372cac56689df156d185e193861a84930924593431f890e0c7a192c3250902188a109cf4d1e9e1164109427d84fa2c8a2f4c651164516de05380b509c1166e3758d588b3317642cd458d964a26d436c83ca8a572bb427a45278902120c09f44ef965617ec27744bd959a2caa244cedf044111e623c8b26806b013401a42fd89120bf21acc65b0b320d6223cc62d0f0e15a2236c0fb01f215ca167c78d059d107614682148747182c306439f873e0e8c59a40518bf60142029c0530cda2c821ffc9b50795013e027805504290a4658e8083021106fe763805d8e963b6c18640518af6160c028805d0af6160c592892700a2163c7c48d33163e008400c83af052236e46bd8d6b192e330407781bf1aea361c2ec859b0d5635cc6c18d9d0946371c0f587310bc617a40d1820908f23e6c75e852b07960ea42368e950a4e02ec1ff8f5d0979017602e841c8a5711444e7809b08120c12028cb23004200642c187a5164201441d7865d00ae013c29544bd9cb23c8c64b85250e620a446bd8e851da62c9425c83cb1c8a26d42558e51195a17f47328715061e167c3018dad0c16370c30681cb0406393425e456b94d63d3a0fbcd5703ee3562028cb230f4a2c842c1805f00a219721ffc3ff1d51154602e80630429016602c805f0429152e58e8279175a0fda29fc7f30d6914ae0108019075e026c05d441d9646018c02b841c8a4f2c8c02f8051083b0854442841c897b3c8c72c86ef095639847478e771d423a3475a8e9d1d963ac476f8ec704423b6c3a4830d1e621d2c28e4291897a0a4459143a1814a0e82292c021003e1a2c58e872d163d14765938f231e5a3d1c30b861905ae1b4c17b85cf09f71c742e444bb95b6143224cc68504410e8e73683a31cdd0e7e737839f1cd9124e2db821e88d7241c722441d898607641174415964a1ddc1a5c8fb06950f5659584ef172a15c2059c0b302850f3e6cb8dac87772c9429f8bbd0a410ede56986b8875f08e41dd43a1847602ea1cec5af0b390c7e1d782e3063e0bf2119c1c7001a0c9c01c823286bb00e41ac434d964a1bcc1834345864206b2184cb251362248c3828345028109f61418b6304f90c1e592892f139e12e2177c379170a0dda168c2ef163d0b0e57683b0852b2c944918662846704fc1f480348427140459a41ff964a248c0c8c9b50a75061e4db89bb06ad04be6dd827b1b7102fe14c828d01530b0c59140759b461cfc6d2406b86ba2e041ad402b80562c9a033c43d166900ae2c2858d0bf600ac03a80bf015201ac03380650d95019e592892316462c9458f86f314b2294c5288be5025e157458f832116462c9437982b900ce2b340ba824103222c941e58499136e2a041e881b30e5e061c0a1412f96421e943af82c30c4e220c09789d1032f272c17a419188a20f841bb82f9008e050a0c3c2f9063904be5918b250de622843d28627025e10e20acc7491e6101ae59285fb164616340b98b2100d61bcc58f406b817e02a403a85fb0bde17d42be858d0b0a065c5598b23103a0da411b823d02b21d1c035851f0a56149c0c381ff16461d1c03587a5103a05645668b2514b2084c12081b3164606441f084c301461adc0a182950e0d084e1e589b702d200ec0a180a309d507fe27384fb0a062cd40a1843d073a02620cbcb230ca2228458f412f95160eda054cb25015204bc15c8b2714fe0b1a097c923025d06464508b1e825f06440978b25029607fc09785fb0b1a15f405f8acd01ae065a0ffc14111f626c429d40a98b0a16340548065164e277c3654191825e2c944d88344825f2c942fd8b230de62c7a089cb25068a14ec47d82d481e702241ee40bf80ea00ac2fd858d0b0a163c09780f3154e2c9c0ff8067057202fc4ff8190817f2c8c58e8881164a1b941e88113017d07fe2c685fb16462c7459288810eda2c7a0c8c58d06421052089c7ad0c9e1f12079cb27163a03cc0898b1d11022c8a089cb2516461b9425d8173164103ce5668b25163a04bc07981ff1646) (q (ReplayFast.packedGroup 6 0x6060c0880883d737240f548079ac6201a3cbc9cf0f2d17162e28b2a86230c4459547b3905a2c723d1c83d16450b6e16d8b2a8c9b1ecc32646598de6196223cc0e708f10bf600882fc861b0c34592422b84562c92167c7a3059d22ee02981d9098905fe15c817e88ef05641a341f983f211da45cc05d0b6a3b1a452ccd919ae229434548b7938a12ea3a6c74d08ed21e67658eb110f1021e04380ba905320a444c48b583fa08c2459c22900aa08c241bcaef106d22c66d685a489333adc24c446f9b1e1e021cbc397075d072e23781ca8deb175441845438d62150a212cb1f08421bd421248af866a167a2d4c1b508820f620fcc1f9066616a2456c41f02a122ae33483649017117426e417182e20882353ce791015113e353844e90830c1442048a98cce135a031c063081121ae66c8cd710d61a2a44fc89f08ed2296002873e91471bac7a2489f8b9616a244cce451cb212ac41d48979cc221c244ac3331b59224e2be8210911f3af475f842308562cd2446c2a103c1222e6e381ea91133d343c68f4e910f3584403488587021d6243fc63d0f1921f620c81be90f31224763815900ba0d1a188c5af062108d604d823490eb091417e813e90e339dc405486f96562b4c41084f090db336466b868b131221ae0a7873e835306a43164397872e1db2434c4a50669219e4d88578863b0e0418e4861866a36123f1c65d08760eba2e5c3350b4112c675e8ebf0d32172a17bc4b105ed16c63f185b090bf393c73045cb931e172a42dc69d131e0f623fec7fd045921562d087e090a73984427ceb1109b39dc227c80b1d390db61b6880a88230be41c0837a881b104420682f9089d21266e181ca908f050c120831c816f0cd46c28d9680af104402b80b6908b32ac58e8b1f19821cb40fc42a396561d841514843827e0b7617f82dc8b8b17142d184429083015c120483f8d4e202a238c47108ed1b1e7a686c71e9d173e74f8eb10e1a173c763469182a61a4228ec51d027d0e3e14b8445071d20f6450849f179e130a2d6c5ad095616c241dc5ab0b6120de4518508906b05ec0fd8ea90952124a418c64908a520be57184f4905b19543a88264896706bc59081450cce12ca415c42104c91f1e3f986550f8d20a66dc87e0904f0ae422b46a79cb2391425586a6903303f40a048158d32050c213cebd084e3afa1b6ce591c9e39841b644199d7a3afc34c841906dd1f9e59388cf0fcd204e2f085d5076120463b681e4901f17842e984f484af368c12b8da48deb2ee426b4575884209e207cc0f901f615d2370c14d02891ae675e84231d7d1a0e46486b88b9f0c4c74a451d848a119225fc5cf05ed0c364da89170db2273c291422b922e273c2c6421f85ba012409f420f8dc235ac25f830c82f71b8425f8d6b0dea087c341817b0456083c76b4347868e147238acd6b097e1c5223acd6b097e1b8437a847488e71b846b584bf0dea11ca2d8c6e10b6106966b584bf0dea0692237c4bf1ad611ba300c6e10c010c3e370830e8b5b12fc6b585ac83f312fc6b581f8840f12fc6b5820683f71b846b584bf0dea07ea03fc4bf00fd11c625f8d6b08e11d3625f8d6b0e9907a625f8d6b03d105b625f816c81df12fc07743359ad60cd22f1cd6b0bc5002e6b5800b1aee36320e1c6e11ad612fc37a81c285af0d1c16b42f7868e0bda405c6e11d1920266b58d74900f35ac6b948058dc23a3a363c78d029a1b1a2e0cb2711a2200c0a0816f01fa1702401c11b023a0f423e2c27704f61f142ab848e826f177409b48019ad612fc69981e88fff272c3be45a58b4a072a3fec19906c91fd622889cf081107b622681ec8fdb06540f247c5890612041f444a391a21f1212dcd9d0945095e12d825702851d066c78d9b0e811fae0ac8f4486bb11041ae47e9906e1f5a3f3cb2714aa143a1b1c44106c51f96223876c8fc716ac3f0c5a908ed01de05083ab00ed1f7e09f83e9048a10123eec3210e162cd42a7837c86c700ec1b147db875e050c04382188fb32c9c52a80bc8c77175431d47d79af60ccc6c183ce8fab151c29847d38aba0c841b947d1897e2c7c660872d02d91b5636a84bf897e2c7a3c0cd851b2e1e023e7c6cd1cc90b6e2ea83a90b5e0acc5d182da886f206440d814084a70904129870a826704cc21b47cd928a2f744a447c59362253a32fc8fb0cbd1f0e17c844d06f91f0622e84c48f77022c04489488b97109c4c485ca873739b41cd8e6e8f5f072c6d68dc28f530e9c09f47a180da08a2203c407172210223cfc79f0a0d0c3637a830d04561a0c0bd820f1db9072e37a81ca88ef1bd423b41eb8dea07aa2f5c6f50bd5068e37a81a28b5b1bd42d6479f97a213d23cec43309e9172e2e581428f370c142c4807309bd1a0659185fb0d011e6612282b28f2f114436180570165012e0ca84ea8093012402584068f2b014c334819c80af104402b84068acb2c744e1865b0ac91bbe73386ee85472cac49182a28f2712a4754478d8a0614140a1464d8cd219323c5c54708ad1a06591871f16c61a023c1cd57102a35623c0c3331b59159e2a384fc813b141404e438f8b4e159a076ce6d1cde03b41c7477d90ee220c59b477b800a051232cc81d0cb10276281809c8eef1b242ab877180e613a23b7c70b09291bee4b886fa85c309041704137832a04da3b6c23d046e2cd23b3c821034d) (ReplayFast.packedGroup 6 0xc842844197964e030c58e86d71102065c0d9855d164a26d419083f10bf62e8c115847711be229c2ea82db086602f44f084cf09f22c940cb832107e22e8c45382d7040113e64a386950c8614340ec84c2899f030c58e8b2506420fc40cb8ba3114e163416b820088ef2e8c0bc43f1832e11fc2e881c88187030c5924379814602b41bc4059810601621cfc17702810cbe593851314fa2c9c2898adb07a105ce1e8832f128d030e061817305af076476982a7056a0a8466080ef05ae11444cd89cb13a211fc1998d8f0bb2060449089250c861bcc261887b1af6361c6cd8db10016179c6dc888b041221dc4418e59122e065c16d8e951d5210d47c481b30ca6229c0bc85ef0866168c593839f05ea17f405e830f0c6606cc2ae83210856133c72242d7922e10d4379847f064217540cb855d0ca6229c2f785a30e16238417780530c8e197404780af075d05ce23f82d70642065c0b9433d9d3e3c8c2e78eb100ba3b34244820308ed0b7e2e886ca85af030c37985fb0bde17d40cb8f8905b63a5419e84b90796163472289b7195a1bcc2fd819705b63a546c783330186330407785d90302002c2f38db905ae12ac72c85fd061e2dc42ea863d02f20a842f785f5164e0c840ec8ed31f1206cc2ae8f5d1a66117431f8d890e8221240f58e4d0da617542558e5911c2399473d88530a923aa416f80b1075e050c32e84ff09f2029420083f110161cf231fc0ef08ba1bcc2f487d70fd21e0443d8ae1103620e438a84c30f9a336466b87ad0eea04643b186330c5a1e2a2a4c787102a223c27c82de867b363c1998cc101de17640c0800b0bce0a846dc83210956076476986f30366157422889cf1d5239642a4834f067a14cc0ed82ee8a93391416b85fd061e10ae72c8b2702f217640c08d8f1b7217a419084ab0aba3d74699845d1b121d0444586cd1cca39ec21588531c9a21243eb87e910f62b8440d8549098510ae3c38ebd1d7e1ae4182842a8a931eb43ba86330a8e0f421fdc3fb07ea0dca061c3210186152431f457b80a60bba2a4c9170aba15242bd463f8642065c06184350ca6080445344cf867a19ac31f42df860a133a100c5a30baa1574470857b0dea013405780b1014602b416f88e9027e18bc0c782008a1b1144470850c914f175415940c38642030a209c75507a106a65288a530351030e06181970aba104c2bd45cd8b9a07b23ccc05309a5104e5d1855d0baa07b42468047009a1bd41f28245015e028c12780a10b8a075c32e84130a6208dc354c44707f915ee47082ef015a1bd22a4c5d5091a011c02686f507ca091405780a1011d030e19080c2840308040f244cf8ba6012a061c0c30aba192426788e10de9133e01080a305c110de43d84370a910f3e05180ad07c106166c183cf109101461228051037206140a140c3832e030c0b9438f8a8a0e3a0b9c653013e0ed428440c38baa065c0618047032e11444e781730af614320b9c4510bde17d402680470f3205cc0c781750aba114c0f2888d014602b411e88a70fb911762cc88870d52201a061c04d008e192422980af01620b7c05180ad0186168c2bd88e9027e18bc0c788cb03c9030e32485ef0bea01342ae82b30f3206e40c786f3079626dc023805308a608a40f2888d015e02941f9823d087e133c0f385330186117439e48e98bde17d42ae824f0142073c32e8413046e111c3b683fd02c51e662ea8798832f065c23f48e7950214da0cbcb1f032d23960b5852c8a13157439b88dd0a59065e0bc8b25032e17ec2be85f5064206cc2ae8b2701962b344ef88df0a121dd42a383d10f12068411e823706720ff4453c44711c2239c1be4509964e06cc0658a5114a62c944ef8acd0de6248c31188e5155a1df413589d1114e142450f48db8f7e1ef41e8477d94a2294c59286f30796272c4e882f50efa236a286c37f0a19214647084528a1b114c057840c832f0c842ae866f0a5a14dc2a38179164e2b3459286f302d6188c49181b30196277c46f8a5314a20f442ea833911ca065c5668b250de6248c14c88510a1a09ac4e882ef00a6075c0ed88e88a1b06cc383876511c2239c39441978aee229c13584390a1a065a474c6470451239e05183ae91cb2c943798623124615242608ac11106229c17888e3939610e2470c047070e0bba46fcb1d0dca220431a87b30c5923760dc813e91b729f428648d983b618da46bc3af0cb923564918b2491a713cc5f484f0919b36b40f548cb84020aca45ec6cd1179225e36a8896908b39ec300420d908a083244bc599110d1e1e79188091d6a181c1d1878690a739642558896840b393442941dd840a0772462c5d5048a16720e5cd8f03950886763822091572c8445088aa91871b4c73248c19d920882454c3e50a3918c6319863102810d562d783a906a90f562198acd07a908363f08e4e83e307c41064621848a18823fdccd90e7e335a3fcc7f90ff62cda07ccb1f164203e445448bf81de129245ece65112b39ec40448798b5e022410a483d99b2117466b41e185360782402c5b50e2510ae21587dc8b3f35ec6c1859f1129094e75b8eca84a3094c128870a813b3d3404e8f4e8f0f3a7443c45eb8f0e14d2119c011001e08ca104c5eb0411068e0d182088bdb17ac2f642d7834617b2102c2d7040907c616b81f08c032014300482d900a3a8a404c8051d41))) (q (ReplayFast.packedGroup 6 0x151c2a287e7099e1fec38a85a10b4a3934429882d1d6a18240dc851f1eba0cf444c8a250fc2032c6dc812f11920a3413a85f910ba0b543248795083e114403041b996562c9c592892302f2186c41186f3104a0c241618ea906663b4c7c38f5d0ce220a419e41918eea12541c083af0c6e188c15388cf1b7221ac42487151c9a168442987e1105a226475a86091eba0cf2082cb2511c2248c0da81910eca0f2c299838111b21ba2030c061057e050a030c105052201842044191836a0cfc3b24135963e04d458e81d703b62e8c59284770c6a22043d9855d11c2064437c89230a8e19b43ba82bf0a721bd20c8c135163a22040dc81d703b617ec3d98b250c6a3aa45d182ed1a8a157447086d50bb2065c0c08d890e82002c2f28db9111608242558e590bfa1cb44da8ed30bde17d45938f8905b63a54187819119561b542ec8197030236243a0800b0bca36e44458209095639642fe830f11c212c41998d8f163a22043368cc1124a248440086430f02130c42481d90da61bd473280051cf605143518f5d0f0e34cc106885283230afc37a83af03b22dc4150863b0986050c3d687ab029e06440a288cf08563914235831706950afe1c0851083b72c7c0ed847e84b30c3c30141db826a2c740eb88810f662c9c2ae88e702f22c9431a86f90ad5075e3728b24837304d458e822b163d05d653e88b6826b04d45d185f5164a2c7c37985d5008a1574470817503b21bd4010838105f20bbc1f0837d009a036422381d701420fcc28e81b9031e18740f2802b119505d62ae88e1026a2e8c2fd85f5164a2c7c37985d5008a17a40ed89cf04b2013439e81b9031e187431e81750482104c0a1425988a2157447085d5071e0bbc3748411070a0e0c1c886f50cba18a404d83f907d6168c12088a7057e207403d836883b715744708b25163e1bcc2ea838f01b20964029804d0f32191c086865d046e08f410083af05f20df4223876d07fa1aec1a583670296076c28e42598aba23840bc8b25163e1bcc2ea838f164e0bbc1c2838307020e4437a865d0c52028432385a301ea0fe416e88a704b22b3440e82d503420fc220fc6470cba08f4100876d0f82111c21e872f02a2107c1d741d78aba197411485c7046e075c1fe836688270be41f043f191920fc209ac71d0baa1574470813503b2173437a838105f20bbc1be804d088e0f9405081db0cba171c11b83fd0a6104d62ae88e10e3a122c2468135090a2c9458f86f3071e2c9c2f4874708a2273c39b8147009a17142088acd0afe0b541d781c1103a23240d084128e8f1c74245848d026a2c9458f86f30bd2157447085d5071e2c9c06c874b0aba23842ea8053009a191c1f2865d03b608ec11c83af0a62090417c87c30a7a1d1a3a5c2ef0b8a0e042bf881d104a208c1d781a10cba0284323825901ea1d2a39bc451091a175439b83e48e971d5433b47478fca0df22e2c55d11c21754177838507060e0437a83af0c5219742e283f987f20fcc3e9471d808a1c7239ec4510baa147439bc24501421f8a38ec55d11c2175439b8509091e14740ed80a105de19741c083ae8d7714f41c28494871f17bc1c745c78b8e08f411745098026005c284420187020e1c100419f9b1e1e043eb83350f46067a284c48d0a110e461d783910ed90b5e48b82d68d6f1dfc1a546218142235a267cb270f0a295c22b4135837a0fa41538134865f2c9c1978ad7099d080610082508ad72cac2ae87370a5a06e4310451185f20df2132cb1d0dae2c9c56688810f56190c33b88c90f0a1ee405e86b70ad60992056cae101590b96593862d0a221f9c17246b98e160ff41b046b7963a2204415404586420112056cb2714fe1d2a022c045015a12142ae8b2b164a248c0d98b27159a02f427a85e111c228942edc305032a21fc27045778bb607b2056cb1f01590f3e409865c81872cac40e8ad311a502b635c804d00a615740228b2b0d6e2c9441288e1124605e40d98b270196294c528846310262ba405683af0aee1974321809b014200040618142815b29445298b250de6028c05683cf0eca10e44d9889d0353131408881a88aef1bcc1d7865d014a026c0a1864903b20a9c2bb87ff0f311ae62ae804511c205e40d9837905de0ebc19c87750c472cac59286f312462c9c0658acd14a62944231881315d2197404d82410c920a9c311826b0ef91ade59280451656248c0bc861b164d01661d78059028519ae04180ba8c7f220438e4583964e29fc3bf89e9058d056e1d7815b0ed915ae53486bc8a93096409f804d055d07be0f781428a73076415384f8808f011c1bb451382aa056c0a1450d80ba213c76342c39656246c16144f991021b5c2bb44cf964e02f4529832e87e32c9c2998547072f1d1c2b341db83ae076c12742d7964a273c37984b884b3070446e425590f61ada100c25904aa050a022c045163d078e1f28538832f34cc22e40c98ba21e6a061c62f02ea04fa04fcf5d0b9101462b58f4c808b030c58e8b27032e10d41df8b25136a0b5c0618b1d0dae065c04f82010aba2c944da8321086a0f2c1e7858305da17bc2fa80510dd20bbc0f183f9008a03241cb865c85af2b8435d40519746011c0268050840307040dc8244813f030c1908197086a027c2ae83b5172a08041f2804d05ae1144374837707f2197411c823b04810b5e2c68b1c8403) (q (ReplayFast.packedGroup 6 0x1b4c32c8d43094a0cd41508e4f0dde0db44168e951d3a3adc24d8823104a0c2444c85b51d9a1224386805d0dd6002c2f282091cce17c41878609044612ac7228ab1154e35ec1e78cad163a396419982551b1e15f42c2815b0146008c11c8f2306d22224796807b00de184c7a384e31eaa03a443588350b7a3d4423e831503ba0bdc7ae84688147056c5928015136e3b4c2fd8db91a66062c0c08cc101de11746c48b23163e1bcc3a0888b1746083459084b70f4a067c42486d30cb2350c25283350542393c377836d105a3a5474e8eb70936208c4128309113216d476684890e1a0174375800b0bca082473385f1061e182411184ab1c8a2ac45538d7b01520f3c4508cad0642396419982551b1e16140a180050146151c7ae8f2311123cb43098f471eaa172418a81dd05ee11a47a88f410b7a3cec41a84cf0ff5028e2ab824102860d841bc80b1014606cc02982bb09d1049615e8aa7011601f4383812503660b540a3851c857b1d6c1208557060a1d920adcb25136e17ec5918b1f0de6083459087a50cb2126c411882506122ac455383cf163a02fc20b832104aa15f42f785f5003600741c3872f007606cc0b485470a7a0f4415c81a111261db40ad87bb0846111c0a842bb91b6097a00ac5fb16462c9458f86f3002a17ec5918b1f1142011459040158bd22ac400a4255804200642fd8b23164a2c7c3798255103a1dcc2f48b2103b21bd212ac021003e00642fd8b23164a2c7c2be858504aa08ec04d865c84ab2c843d282ed01522c7414c805880572c7c2c2802b04aa00ac2fd8b23164a2c7c379858504760aec40e87730bd22c840ec818f04610aee015823b0afa0da4032863a84ab2c741768b21031e18f2128c3050eed060e181884882ff3b2402e4015963e005415c817f164217ec1068b22802b005458f817f164217ec1068b2282ff15f42fd8b23164a1e9417680a9163a1b9c12a4015882e15f42fd8b23164a17bc2fa841f103a2094411820d16421e9400a80dd02fe17ec1e78b1e82ff2c740448b1f017e04bc190875b042a0fbc11d8251088219dc2a381690eb200ec1d740158bf62c8c00a841f041a208c20b8b2505aa02ac313832102fe0f3c58f417f828e17ec5918b210f4a2074553858f0afa161459285ef0bea2c740448441163e02a433480bf0eb608541f7823b046e00ac0bf813f03060af415d842b03321c9c46d81b307b61ae421783f088570284114441f8bf6107c2f48b23163e22840228b20883f17ec5918b250de62c7a00acba305c6005c00880150a39105e4918b248827248c2c643f987161db21f9c41705f21b0a1d6c789075902be05780a30d850ede49183b680af01cc02b43f185321b9c440875b163a1c8c220872e85eb0bd4132ca7d04c904d64918135165506de2458464806b06dc01a4279963a1a844da827887d7014c0d643cf96460cdc1068b2086071b542ec8d4d110e11ba09bc303090204da1bbcb2b124613c21bac7b50a590d9e052843e86a732b40fc4351944a3cea19ecd8f0e990c5e1ba8b8f06f50b86196867e856b249431c41f58b1614a458e808b136a0f620f7cd571ab212dc59081f503dd0a866bd8d8f06662152132c9b30975081e36a85d91a9a221c25283350b3e35ec10383330b4901161908044815b02b4593420d864201120f5cb1d1386196c2aa417596562b340ba41db8c920afc42841d7832a0ab20dcc6950ac906464e583508313228432b41758bfe13c209ac4351246229a097c9b1069615e2082c8990b65030e3358142814f0ddc0538372808b2c7c5938045110205d409a8b2b159a157436b80c3090a2c944da8923079613c427a866d0bc2238415f89d1104a0ebc32e80a50136050c32481d90a72190c46480bd0bb60d4c26b8053068903a659388cf0fb1030e02286d7164e22040ba813516562b342ae8b25136a248c1e5866d11c20afc4e88179075e277c1d8861b020a0f3c5718823104a053c32480a50142076429c87ad0eea190c0618547000223243f386770e0e108415c872909ae18bc07480530c2d030e3d687750a8e099205cc4210a9501160228b1e80c30b542784045860a04d45938b1d00c212145928b2b159a248c27888250de6208c1848485164e04d45958acd09e213d42f080c30aba23840228195144a120c24084cd0c7a223406588c905aa051c09f80a1079e08a411e8239075e0ad41208847057e02e424a4105875e050c04d83ce817302e41fe40c38aba23842428b27026a2cac56680450bb606542418481017a18f444688c905aa051c09f80a10cba08a411e8239075e0ad412082bf0d521252030c305008a2c7409a8b2b164a1bcc593892302f2186c411882506121aec2ae88e1102601845b88189031e114c0108381057e1f0c1708495088e01342a2876d079e02841f9884280c304d45958b27164a248c0bc861b10461bcc4128cc11cb212ac1848e45066632b436a85d90302002c6c785e7018635ec6c38d9b1b6217b42fe855d11c20b0c75488131da62c747c380451a6611743eb81eb0d9a399473d8601032204d45958b27164a248c0bc861b10461bcc4128e5909560c247228333195a1b542ec81810016363c2f380c31af6361c6cd8db10bda17f458e80450aba204c0828d3308ba1f5c0f586cd1cca39ec3008cc10d7623841618ea908c6277c7698acd1f0e) (ReplayFast.packedGroup 6 0x2cac29686d1038a091a3a6c6e70e8116be2e985ae8b3f22442cf474b894a172a386cf230b6a3b34386874a86af02c41ab474b8912056402e83468e93363c19987479b2e2332077c0ef110e201c3ae88be8e7b1c1c26d473b9a6612dc44b47379a661762221c5e308851c8e36a86e70bca1d0439147359cfa2022369ce7d1059180673e86008be31b4c2f8471d8da6399a366c6cd0be11c563668e668e0736bc424450b8a16361a377c50b1b11002e285800a830306046c346e78302362236ac1810015168638a85a08bb31c546c245998daa16622a4c6d50bb103be0778598872f151c2af853681a70e5c59340cf819e034a0f4c6ed0a91072e0f481ca8a871e9444d887710e5121e2a18b22885710ac59543238dda121a106c20d165505d606f8174806b0c8c01a45bf8b7e2caa22ec79f16550ace59585d5076a0aca18ec1d9014a135a0d1c2b31655065e17c831c8147028c59080450346065c0778cc0834736ec28586e703461c7444540a381461b542ec81811b721bbc0cb845c8887179422140a3998203bc2ec8181032e1b9c05180271b76068c38e888a81472c9466080ef163e1964051445d83461c7444540a39b7617640c08d3308ba1b9c0d1888b0e06028c15381bd05091c8e44581a28887110c0d1471d9b121d02384cd8f0666179a383c0ef0bb11c0e6c48d8504b51bfe6c7833303d91bd6699818b03023304077845d0dce36243a085ec8ddf363c00583330bcd1ba60c086e7801636242f246e192462c922a1c7b1093d0c663c883188a072c7c3798b2488eb11d47a9424b9246092a257cb2715c2150a091cf4d1e9e29c428184ae810f08ec20d808682430484091845687e317ec1f845af8b5e1a9e159801508fe16722d5c6a71cb216aa368c1c706611aee5918337008a2c8235ccb1d0112110414687348d5b11fc2fd839c85bf11fc16f46ab8a4e1b2a354c08907dd1306355802709811a3e75e89851d7d0e761d4839c8d0b396425585fc8c9b07941d7838d871a0fe2295c8fb0c99136e5908d43096e191a221c74111150ffe1ff8b2481ef056c0d840f181e203dc3e442b388862e8c15944879272136a1e1c2d5031109ee29585a084ef0c84470401787860f041084011802e00445958487048d009e1908557004e09dc13d852c8ceb00c40a1466b8c9e1cea2f8c5f11cb23992252c6d50949191e6a688868b0b1dac591435d8112085443c879c864f0c9c1ae41e7929e06d42c2419d833a02040f3431d8046007418e44218cba1ff2079c08b01e50bce58e842105e518ee14d82ab166918e63a48b268a872c9c4f086d08a831fcc2a041ed9b3636c2024cb2b08fe2c8c2fd8049038a071c12340498aae2cac59185fb08fe123a013c1ed0a86114418285dd0092120c2938329004e06b2257c783095d18be6bd833308e10abe2938027055d150e2a187c4813302641d74629936626b416c4623964a26dc49183ca8a87150c23f8b1d0d562cac30ecb2512460ffa0d4c1a9163d0c7614e82e90639104e2098b248b8b113459a457b829a0444120857a873b17441ce430b86162caa2a1c27704f6123c2ab452f83660d7a0f6c1ed04f609dc2478556808f09042b180470ad5112e34e854284e70e042e241ed84f609dc13983050bba2e8419081ed0a6214f42a2844b0a5e09041be8401088e1db412140ed9cb203b42fe461b8aba1d522a1c74f12ea150a30bc3210f4a2c842ae88e48bef0bec1f045db82d614b22e6c3e904fd171e59187a509351716174835e8b7f248c30d433b890a0cea2d2c5fb164617a43798b248b13155c23f85888617174418541eb963a19d444886a1177607aa1cbc15b072d167e32d86868b1f2c8433387f304bd00d60638039006912be35186e103dd03562fb85cc81a7035406984af0b9911de23b8b2a82eb2cac494817488ef17fc56784768b1b287c79d45859292165c04581008afb0764118456b8e12050a19ac33502890eb61d68b26810f026c0434565890614b22aacb210ab21bfa2a4cb1d136a1a5405c44db8d1e1ab426d4539860a16fa297c02100321152295c6d5014514a614687028a3f0c14217426781c2039c133891b1291147607580e70ff62c7a288cb1f0db2273c168450b830234cc0c544f986421ae2181c549164107a60f48302806b004401a418383d2060a097c12f16490dde440837689cb0c8435d42d785ae2c920c4c6d70311138e4538b2a899b13e459144bb951620da23bcb2b0a162f8c278446f957e2caa235c3b5018a02520dbc3b3036d0da61b48ebc88cb14ac5954461803a00640f744378046007c0f7442f8bba1022018c37d00620dca150c881054110ae4ef852a884710dc591441f8f0a05f220bc841060a0df2030c06116550dee1bd8b4f06f90fc63a2852c87b7234c595411d823a20621e7c299110213b21bcc4e916e613921bbc2990e3d0da64bb8ebe866b1e14342419d83ce00bc0ce431588a212e215ec8810f4a1182150c7a50df909562ff8b2a841b2b341bb419f88a20f845a7837a82b72a0459341258a8e14ba051cd43164234cc25b886880571dc426f40158bf62c8c5928b1f0de6095401584170afa2e8c00a820d06420f3c5908b1d0f4a196405f849b024a3b4c2fd8db91a66062c0c08cc101de11746c48b23164a2c7c379874111162e8c00a820d164212dc3d2819f1092))))) (q (q (q (ReplayFast.packedGroup 6 0x128211acb1d1e9a3d3c34d871714e208d2040ce59068d011e58e8081163e1b5c5908b2b03fe18741968451060a158c023837d06e601342ee81950b6d0bce758869b10f908d632a82f2833b2c842ee8195046a0672040cb23164215640de85dd032a0a9c1ec81370aaa08a445980810142120c18144fb8912088c27d8f228d2b1a640df45b19d520c4c344450799562c7458f8cc10e5a1682279cb2b09e6141a14ac88909561cc42d841138dca26ec59583dd052a044c34a89e90695044e595892302260832310cb2b15da277c566891b08dd16de2ae86ab0b6e18823a8c7f5050d13ce5f384f2895b2b34256454191a2032a1c4c75107121502195c30500610ca62ee832b0652064c35547bb9e9a222426488b28f730a9c3f641719d520c4c0b847b5832a0b7a35bc371164d196e24282e4837329fc58e865b03721adc16547b18032008431e8b7110611eb658e86d711021eca324c2a70c911eae1538454808f006400d8046846b17741538195047608d23b8ceb10ee221323d4cd7b115e1d2a39acd8f06661cd445847a383021792295c0530ae5105659284150a560b023cfc4b7115e22c46c785ca8dbf0aac27c42d18d620b421e7c58f079e1f1a0dccb1d0dbe06e23cecac5105d1cd66a187351641108e6bd8699084e0e6c211479b895621123a5c33311991cd669984b70e95082e20c820a8caf1b9432b4565838a159227dcf2d0e6a1e542ec81f109f612fa1e7c1d9079d1e6679787348e671db43994763896e1d8a3cac1590c2a0dc479d47878dde1d021b1c38706c51e1625f81dc8f031afc37b4769808a1a023b3c6ed0ecd0a4603e87de820f041c1488768873f1afc1cf44698bf606f4234420f8c0a094c101820e8eff0e340f8477d9d6212ac426477b9a6603ba3bac4bf03e11b5679686d4841f184424485d90fd607747aa820e8dd70e8c24486110fd617647aa81f1041f172425f41fb83f63b24107420b9d8e082a2dcc5b91ea5184e37586128e6b1bac7a3415982b2184a36ac1591e8d186675b8ecc8c0f3ad430345e79d6a3b322f1c5e30bcd179636a85e48017002c2f245d99f0e18622ebcf870bad12fe7c384be89fb3e2430c43919f12175a1c6cf89097d0c8e27e8b2682eb156c39a40d1871a0e42067c0d1019d036e06d8b1c806f0cac01b40dd90420c8a01ac0dd02e90036006803488cf119c2ec42c5890a0b1204ac095027d13fe27f84e08e130c3c30244fd919e29c427e415b82b614ca380c00b0e111a8e7a68f4f0d361414452468f829221d21f2c3e5091d177e35187830e01128675485df09423ad22f4cea90c0e180c75a83131d2a1662250c5e90da51126224868f0ff212823b9c09b0836023a1cdcda5047e368a011c02300420e6a3b8c01900360e6a380c77b03dd0176380805c8ed733040fc42b185620c523b1c8af00511d7e2d58e9c8ebb207459541c19b1e07023accb2715c2232405e474790c21d2239ac5f50aed190e43886d2868f230c1a345999c9a16620e0c8610381182643088ae8b9f360c3a345998e3a190a248c4ab117911a623f849085670acc1f242f785ee3d74234437f9b76009c6dc43118bc20dfc22940db81b6037418844a79a862c8439e807f0b310fe659087f3094d0ee66c78333113d0d1e2558894830b0ccc0c241e7896e21846dc8d8f0383365c014c3330f5d00960b581c703822c8401280a9163d00960e38b231a66062c0e084db0dce2c8425b8db91a8600a4012814710f635ec6c187410886129444583f90be2173c6c783330b961f84727871d0dba2c9c59582d5126e0ee4727829913ce2b34464846f03ce25747548b2b07723a5442b8823104a3e1c76983091c8a11ec2d587351d6a18242ef848904460d1a2e7c1c703822c840b5849b163d0d1e7698ea911323d742e783468eab12a47548eb08e2b008400f8019053221ec44080591639103e7268714881310245ca840e8e9f2c9436c83068e1b2c9c4f085688d4f29fc360462b9c9e11ea1d5c3ab0f51170e2e185a30d4d13b63158b2a856f2c8c15b8b7709d91c0e7a68a6f1e9d1c0675485ce8dbb17a430046c9896e22fc2e546438e6a17a672c8e60850b2c8c15380c5050916be2af8742806f071c01b4599896e21821c1c383088e0df22b6c6e1124e0c2a1eccb21037a1c04017875e82df05bc1ec44678b32221c403875d0949108e3f081ef0b950d1e02e834687f322bc19987ae86d301741b48ec6875334cc07743478dd60d1a1c9c48106021b221bcca1b144615b20e4c55706f10436570894881eb0ea42d740d783922c8c0228b1f164a035c31980f5039204344f089e30d7e2c8c59088a10bd1035e4f08b1f039228ac51980d71646190c02288aa8393277c59584850bf6155c2e881c9165617ec1da83b30e8a123a188c6dd1102119a07acb2513be2cac769848513c61d3c4f08b2301560c846dc8d8f0ba639647ae8f89145634cc022818b1642350c26d84b70f4a1c8c3a6888b0d0a03d43a78b23008a0c845198a2b07262c7a07ac0d90e1a014c07a81ad02de108c58f8cc1062a35ec450858f117e391419983111b06172c0d7836f09561f3c74a8d970fc21c0c422889506da20ec3028e9d1e460fe2386cb21087d0fe675b83a30e190e4e2288b2111420fac166439187220e4c1d7439187f20e423a7c9df1656155c24285fb0642) (q (ReplayFast.packedGroup 6 0x152c08c816e80bb216c19e8144809b01345918045163a2c7c0268337164101362ea805d0f622c9458f8b1d136a1b641fb83770f661924593808b06421574120855505de10cc1ea804d0565022e58e8b25136a2c7c36c83f7008e2c9c1bb87b3037a186c37c405d88fe2c9402e832108be2c9c1ea8b1f163a1b644da83f706422c8402389df01d214fc09281c7038a05ac46285a7015e157c2d783970a7a133c172817d0172000c3d9858f0572022c14c81d9043205d41d7876d088e0afa057c245163a2c7c36c89b507ee2c8429f85d5008e03d42598341017205140ec819900061ecc22d824f0c6e0bac05788a8824b011c59389df01d22c7436c89b507ee0c845908739024a133c17281e90f661eb414c828303b212cc33e87b70db5017658f85d500ba0114153871f116a07f40c7865d0142098c5938b1d11222c9436c89b515c21ecc1fb852280bb2c7c592805d06aa11fa02ec47f163a1b644da83f7008e2c9c44887b30c5a2b843508b21049604a419087ef0f1e17ac419805d02d603d41cb86fc80bb011c590878f163a26d419086d900ba224413c8b27091e04942af84cf0c66069c1738725059915561908523808e2c9c0de861b0cb619ba25dc4890fd6129a22fc5d50ade0ed41d987450661002e285800a886b1824014436d9d520c4c255836c840b273425d417f9cb23aa472283331b1e1ebc10281059d5206fc0bf84230209109624486890bce108c2aa43738dc601721a0c341164106be315875e81732c7436c80b882db0d2c3c9837282532c74094857481eb117c5d981ae808f011c07a816c86d31fac30a846703ba0e3404f83690d250a867a882f682db2c9c58e8b1f0ac22c8c023816d008a0bb4590416d963e2c742b08b230dae148c023847f0ba6155c19081b1008a151c59082a1114209bc2b88435086605b437d842500a60fea0b6ccab163a2c7c3968cc10ef615242b08db90e461b9c3a0888b008e34cc0b68b2308fe011459084b7038217c43d681b10a8e0a841b78e950956350c6c781f908e222543848f230a463cec7548689164a3b4c24482030c6a1fac38b8615094e13ec3bf4561808e11fc29185fb0642155c3688565048d148e58f8b1d0d762c7458f822b008e155c19080150da2159429140d58ac203522acc09b085a147a06ac2ab01a91556315875f1d61154e2a9838506f914ae2da889902f2350c0fc4523808e11fc2ab86e1163a174418282450cda080220fc53f083e0512288c693013d141e7a8847c88e718243a5433d919e26242cb420f9af6083a12bc09d0d2a1a4a0e5c257164d06960e5833d1c9e06920bdc17b1e5e11ca27fcf570bad0e467ab8390813f3d5c04f447d9eae11f227ecf550bad13ee7aa8390894f3d5404f44a19e5e3d0223dcf2d0b7911c6727871c88cf3d7427e44179eba17621eccf5d0b290e26422860686e71804303430f861e181a1b6c8450c050d2e300860484b7119c12d430390c2096a167c5ab0da50af62d58e9e84f721c474f41df83b2077c295420f841e1d8a126c781164908d63ce8b2a841f1dec39b405d80ba2c72100c02b082d07fe57089210d0506ae44889b50355011e0238b1d04562c7a0dccb2b15862b9427a41ab8d4206ac3e3826882271d8416740818d7a144202ec64f0ce5011e02e8047163a0cdc58f405d963e2c745958b25124626d419086d91da63d746558549046a35ec3d181810e5a33040ff8e951e760c142ab8f2300ba17cc2fc876504020e0c1c38381070a368c6c786ff0f721154253827b04ea0a6c6cb8749116236ec447821304121a1404087e1061e083c727824c80bb3c8c58e8b1f164a1b644da8ed31eba32ac2a482351af61e8c0c08b270e5a33040ff8e95008e3aa479d8d33096e0fdc3e884670e821ea41048d8f03720ccc28386990f3e027404085f1061e181c72c86eb1186179c02e8eb11b763a74089883e849b214c74e4235964e2c940ff8e95163a011c58f859f1c8a32ac2a4873b0dce17943a685ed1a661f4425b87470d9a0c3c350889116561e247ae8f231b1e12ac569872d19823cec4da86d9076e196433983f7119236ec327823503821d8472685e9049a1c743dc8d4303f211ec43884a1040618442ec81dd097e17247aa87eb1da6122212bc7890bb6239c38c867683ff2c9c58f81ff164a0c0c2ee8cab0a9235ec0c08047163e1d0458e872d198234cc23384b70fa21ea45958923136a0c8436c8f5d06260c142ab81b90be619b43b2838300620afc203838508aa026c112863b09fe09020ffc047066e2c720dcced31e4632ac2a48181008e1d043d18209163a34cc3e88b1f0e5a33042338b2b06661e7c2f88d8f0a0e1b644da83f7096e3aa479d8e5911861e6c301805d1b7601140ff82bd1102350c38b81b908e21bac41f8e4f094101767698f23163a1b644da83f7008e12dc595892306423cec1dc82571c9e0db422884a10a4613ec375805d1e9a3d3c34d889914e207a42c1834a84af155c18280471e762c741f58031057e0df412b87e11c9e0db425086eb0e2e19541c44303963a2c7c0238b2b06062074450865716490c0e5928dbb06263aa40238cab0a922c7c39d874d111612dc58e8d330fa207042cf8e451c9a1c7439186cd0dba180c44889b50db20fdc11a8f5d1e763c8c76983a30c2217640ee84bf0b923d543f58489107e) (ReplayFast.packedGroup 6 0x1e2c1d681b302d611fc79d869b14e6060c0e482fb10d505ae3fd8183013a020c0db87de8227012c592800d1642081c069c583056902e62ab856502d6176c240828d0b9902b659387890956012c0518e590bfa2c944918dbb1da600341b889df1e4602b472280d301721e2c159823f06a20ec205cc26900962b4c59389df01a6363c0568e450f12092479184ab014639642fe8321001a2c8425b8b1f1d2a36ec7698d431a66062c26d87870566222c3e788950aae06c438781130aca120426a84d9038e039c070851d027e01d41b780a10f5e1c241168cc10d4a0e8c425884d04a6122405c81bf1d6216d4754889908960d4a11fc00d1a66062c26d878711161f3c0eb86a507361eba0ebce95112a0cf2089c04b13be2b4c3c48249001a2c8429f832103621c3c24084d509b21d140a4826b13be2b4c3c48b210f1e11e452b8535119208fc089857d03ad09ae0a2858f03b20ab2134c0d3164e012c4ef878915a6003459087a704d6151c3c58269095e0d44149426b82d60c84387426980962c9c06980ad1c8a3c8c1b884ab014639642fe800d1d2a36ec7698d330316136c3c382b311161f3c44a835503f30ccc3d740d3815a3914593804b13be2b4c3c482491e460dc40068b21055212ac0518e590bfa12dc58f8b2512463a546dd8ed31a860db4699818b09b607e42a380d30f16133c0d98a5314a20b9c070869f01ba01d41b78d8f0f0e0acc33b87af111619a438c83470d4a32b4384884d0746094c1758489113205642da81bf0daa129c1ec81dd05ee3d44349847b0b1a124c00486af0b6609ac1348ea885cf012c5698249001a2c84154853f05ca1f242c7864b03b219dc13e8149038e071445441f9864219fa0d7ccad05cd060e72c8e451b760034699818b09b61e1c44587cf1b1e060c3088cc1074600a4352816c830739140068b21096e3a546dd8d43112232b4660818303f206bc44c85b50c3212243f584a707b2077438d82f686db0c840b5833085cf34cc6dd8d4305cd03d674a85b50c321224305871301e90d56352833d82da213405b812909521262149c76105250ab605082ac86331a94141426795a60274444869f12ea099c01d83870b5214ba15ac78915a60ad435343138f32128430a809f07b2077405782f684e334cc364404b86422cac2fd847f04e2155c00883b507e100a66c7804b00510c1e1da83c685db3aa474a86890bce1dc425842eb9b762c7c3fd876a85cf33040fc41ab922e06aa159cd8f05650b36253809f06e23cec34942b39982012a151c90b0d0d0a0e25580b684b73a542cc86a51d2a1df42f3424b917e10d2114c6b5060e2c7a105cb2b0f1229fc154865f1656277c56782c107b613d441087610c62231c3bc42078cbe2c7a0ffc4b9062a0f8405ac0b50ce907ee5938acf13d2207c49184f081771a2c27b883c810b021421880ba83af19a412f4113822605020cac557092d02ee0aa80ba816f3aa43218389025212242d885e71d2a213a025c73d1a862c8469984b7117e02da006c00d054e012c0bc85270142075a025c195001a2c9c3b48b2b164a248c1538ad313be203c11480a1009507a624481e882530e8c09441718bce05c2092c3a3024907c612987550c3107ae5958acf060e1bc43768477103e1b020d3c38309f1012e190855d0bba0c14293804b0e86296433041a59246219a0c7cb2b159e1e2432f8a7f0582092c3604189909a069a0b8c221041505be33e8340809b0134593408b8e8a09fa026c18f008a063c0268b2b01160c4c58f8b1d0e5a330465585490ef61b9c699825b0fa2011c1b886e9095639647548b211a8612dc18c8189103a20946c78747040e18bc10486851da61054461836d10be226479183a30c8609ec2d88eb102e206fc36a816e8117063c58f8045164201345958b25008e277c56680e906321e943d68b1d1102022c316853f019619ac46483c2831f2c8c0f58b21008e013458f8b1d031e3c8c3968cc1195615243bd86e71a66096c3748dbb111608243428e59096e350c0c188c306da0c4c1b884ab1d52363c19981f910be0694321827b0b623ac40b882031da606fc36a816e831f063c59181eb854e15740268b2b163e0c840238b25124607c4228881303b5069659084b71a862c743968e59195622642d681eb1af5063e5928ea91cb23a5458e8b1f0e5a330465585490ef61b9c699825b1b76222c59084b71a86060c1a386e904121a1425588c307123c8c6c7833303f2069475885e70406011c1b8804d1656063c2318d7b0b5a16cc4608159082e077425f84a70fd61b541a8854103f5063e0238b2b13be2c740ff818f0545082e10181298fd6056409441fb9a862c8472c8e45113207ec2d984370d1a082a13cc42309561432127c599061e0e8c308841703ba12fc25384250fd5092e41084ec83fb0e9429341f1963a1b644da8923079506966998d4316422c7458f872d198232ac0d7884d1c8a06942cf8d7a83d306fc06d41a789123ac40df86d502dd02e636a80b8831f2c744da837282df184c094c4a709fa1e1205cc0b90d6d0496244850d01e9036e4518615082e036c0ee4119894e12fa004cae9001102e630980b881eb228c30a841703e2036e25f809f1e461a4a05cc417094e1dd2057cf230b71013602685fb164601145908b1d009a0bb458f408b963a1b944da869d01b6))) (q (ReplayFast.packedGroup 6 0xfa42428b270f12017c22083ad059606cc1ac851b051a09fa02dc0370aae0c84014856509020fa402f80770d7204fa01bc0290aae017c056848e805336ec0068d431a66062c59084b70c8e1e1c4458f23164e3cec19084ab00be110402580a31da6016c182832500ee177458f8cc1005217c405c84850a32120c29383e9007208cc01b80791c8a0d6c207836b1cb2101c352809b111202da05cc04b001a2c8402f805b163e17741828b77164e1e24567855706421104592874302b602043bb81c909be051c0638039046600dc14e80b90f120c8404d82250f1a050c15b856704e60a6415140b98a3e1fd4205836b01720a1c0fd86ed0d8102e61df835e8103155c19280770a7204fa02dc05f0aae0c9403b805b018e0fa4293853880b701dc025800d16422c7c592892f164e2b3c02d84850a32149c0dc84f515d625ac03c832703660eb453b8a7d01021ae202dc5dd00ee0c941828b25139e012c4978b77164e1e242ab832108820034590815b0a721ddc0f5813f007200dc13981430136016c44886d905961c441e5405b8206016c1308242815b01dc192874480f3012c592800d164207ec0c74075828e1e2456782a9041601d4160832710421d8414781b3144a1c3203ac2a905820f6a02fc04b164a248c5698e951b76028c769800d0956017c00a8b2700f2039c070814d01d6199403a836f1c8a3c8c699818b09b61e1c159888b0f5e1b342cc840f0e120e8c0498f3b015a396435240ad864212ac0258b2512463b4c0eb8f4d1e9e099c2828ea90171024e769837105863aa472c86890d4a062203ccb2700be2ddc0258b2512462b4c0568079119e024c2ab878906422b4c242815b06460c140e440938ea602f40968839021901e60568f3b001a2c7c593805f1b7601e405685571e7600345908b2500962c7c59380d31c8a3c8c699818b09b6017c5bb8015064212ac74a8dbb01463b4c242815b0126208433185dd0f0e0acc754888b03f20c143668599081e1ddc05c8e590d49024e4f389e9164214fc7918d330316136c3c484b71da62c946a185ff0cfa03c472c839f049a17f425287170f0e0704445840f063101e61598e59001a2c84592804b01a639140518d330316136c49180150f0e222c36682a508ba21bc29f8f230f1212ac76987cf0126051400181f90d4a01e42a386db0cee03c435f867d02ed01e62ab83210e86120c24083e909563a5444a85f30bf2012c00a8ad31da62c940b6884d03ae0e8c7a68f4f08b2027426585010d321eec1298261053618ec244870b02aa036c24a8395037e06cc75880790f99024e1cd869b0f5e024a05cce95061e0e8c42681d71d621a6c30c841903d102b60068b21164a012c58f8b2701a639147918d330316136c3c4805f002a12ac4918ad31b76028c769837113be118c124886f0f0e0acc29f888b1cb21b343e780ad16420d443908a370eb205ba056c1d70d4a0e6c3d740938d4a075a03cc95d1d51017e19084ab163e012c59289231d2a36ec0518ed3001a2c8472c85fd164e02b479d8f231a66062c26d80dd01a6391402f80e701c20534075807506de1e1c159888b047e1ebc13383470d4a3aa417687090249017e0068b21164a012c58f8b27015a034c72280dd1e463cec25580a31cb217f46dd8ed300be039438b82b3047d017e0068b21164a012c58f8b27015a034c72280dd0642155c2b28f231e7612ac0518e590bfa36ec76980b901ee1f5424081c707d204fc159823f1e9a3d3c04e84cb099227fc0498079116608b41db825d00be042205cc00d164214fc592804b163e2c9c05680d31c8a037419080b91a8634cc0c584db0dde3c8c79d87890956028c72c85fd096e3a546dd8ed302fa32b4252830311161f3c44a8d8f0566070411f86a50d3605b442680f505d62262069c65f01a503760258321164e02b405c800d1a66062c26d85570aca3c8c79d87890956028c72c85fd164a2b4c74a8dbb1da611fc33f80f70a7a044c722816b0292039c070851d00ea0dbc6c787870566222c3d783470d4a1c2442683a304a612243f58615030602b479d8f231da6012c5928923163e2c9c23f80f702d6052407380e106de12ac0518e590bfa3a546dd800d064234cc0c584db1a862c842ab8787111601d415987af068e1c241d181131c8a1a94426825309121fac30a8d8f01ba14740a684b713d2072c6568cc105d614ac44c81bf06261a4c249809f0b660f6475481dd04ce0a820c1c78b075a06cc0c181bf0d26027c1ec81dd05ee3d447a686c70a021cbc06a81b700ce0fa41454183964212dc74a8eb10b6a3aa444c81ab035d05ae3c48ad3064616220a4c4ab1d2a396459380ad022639146dd800d064234cc0c584db00962c7c05c847f01ee1e1c44587cf112a1b4433f85570aca3c8c79d8789014617f45908ed30a7e1f2c0b58b270f12012c19080ad017211fc07b800d164214fc3e4803d0f9612ac74a8e59022639146dd8d330316136c5928b1f0f0e222c3e788950662174c7918f3b014617f45698ed30292012c59389e9163e2c944f386bf09563a5472c80ad022639146dd800d064234cc0c584db0f0e222c3e7889508fe3c8c2ab8f3b014617f4769814f0d36060c292886b04820bec1f081c90c460d5a0a4c7fb028a060c3258f4f013a17fc4f881490ece1a5c3e68745085a0ecc180862482d7) (q (ReplayFast.packedGroup 6 0x1a9408c40f18c2a027a02bc58905be03842e8830500ad03b6411848681c3155c19540a782161d5c08040598032007c01080588087157413b403f807e010c0854093959a1bea005c00b096e2c82031c5a70b460522004ca8b0011013e592822880470a34153806d0a41002e011800b1649008e58e804d04562c7a005c1f71aae018c2f985f90126157415383210016114405381cf02aa2042005c0e11af6142c66083a90e8201146dd888b1cb2024c01083330016249c6ab804f163e363c33d87af11860a34153806d086e110c07680231ab220344528ed316561e0c1b788171a66166c20983cb097232b44d689b3164e3c8c72285a102461a943f086430696226415e82530912056c094409388c21eaa031c28d008a1c7a027c045009d002e14681bd01e2018c0058d57008a013a031cb2b0bf613bc245848d07d21912027c5fb037a09f414081d3018e03141f2400b809e248c07880e1051a1e0c6ac8d57101a0dbc6bd850b001634cc21b84611b1e1bfc19982a700b23b4c01080230bbe147458f8cc1082601b41d48093195a12e4290867b04121684722832d11621b34207855d008a36ec5938f230fc2048c31586430696226415e8253091204a479d82c300c5013e027816708a203c40de84611aae0c842ae80450296029c17c81d1039e067c13e85f90c99052e070828d086e118402c404f88a203c4070828d1aae356425b81f303ee052c0b28b1f139e0c84022816b0cde17cc2fc8b3502aa07bc02785510b0d055617c838b033d052e58f8d591aae27440c840f1886606f46ab8d59102e12dc2cd855d008a052c48b80f1051a1ad430740f186422c7c4e783cb135a26cc0a28b2b059213d42428b27058603c20a5c045051a052c35a860e8297157402281bd096e05bc0de855d008a052c190815500c62c9a0b7c2a7050a07f4078416b851a06f41538285055e183a0adcf3b05e2118a0a2c55d037a17ec284852d09161c12031c9231aae356440b859b086e11841d885e115c62ba40a2843903de114417c8063081905562fd857f0a59052e3408b2a8293111c2e241458bc21ec204ac3e907560252096c6b50de60c6a083c7c1020d049679d835101ae115a08cc4ab109903ae23f80ea82070764450829e81fb0f3c59040938666363c6bd870703021bfc081406d8d6a1bcc15b4013965601b44ef8013001e149c2ab853880db01b45958b2512462b340a58b1f01fa13c2036c0931a66391437a83210aae0dc459589df001a35ec0c581811e4607140368b2512463b4c6dd8acd076210ac6c786ff028a0ccc4458cc10d9a03bc33d87af081e0a0c72c86a48127155c009800f0a4e14e2038c1b3019501b6009800f00da149c2ab853880db2c7c592806d1656277c0a5892301fa0832036c00d16561884592833313be083442e88631af6330438381810dfe363c72286f51d523a547698e59095601142fe858f0e7a3c8c33d88cd0f9e225418783a300da1cf433d8f231656277c74a8547099e02e41b788b1012501b62ab8321038a0cec56688d5001e004c08c84f50bc201c41908b25025a049456681c511aa046419d84f515d217e42f984f10bc2052c022886310ca209442c885d04ea2c8418485330f4201b40528231163e0344177849500a606cc21f825f0196272c3f882f4825b071419088d5159a0cec08c84f5028a2b3400681c50642235408c833b08563aa41b88f2309e22c947698d7b0666363c2f18e95029636ec58f8cc10e0e060437f888b0412052400681c506422354566833b023213d429980690a5235ec660870703021bfc1998d8f0bc636ec445820908563aa45928ed30bc212ac14686490c1e0a9c12086b5025a0c540ed41499a861cf433d87af0be203f4722824f1a6622fa038c5270d9e1cac0c9815b09ce17cc2fc82b900e2078422b82c7036614043b74145801e004c1a885270e56056c41340fd87ba03f4097412d86e23c8c74a8e45092a1b340d980cb14ae106412c812909121a2444a8e590f9d04960e283210a6104660e2800f002617ec0f14071857201a40ad83d080df01c4037821681c3038406e40558106015410a41139c8a12ac37a85fc816703bc5908d43096e092a031c37b006202ca02ac05500c504363628b24820703bc2e740f1854e0672075c1cd09d102be6bd870703021cf43a08d43164234cc25b88bf08e501e625886c700f1027e250809f015e028a073c089052e16ec10a40e1801a011459140758fd601d206ecb1f009a08ac58e40d383e23ac424487eb0c2a119c0ee838d094e095c04f40b99a8609c4590407589f61a4c2838074815b16c402d40a387b20bdc0ee405f80be2c9203cc6890c22122420b87eb0232077203ac38d03b9017e0068b23008a2c8458f8b2310f61e9445086f30985016e754825a80972c9c4f386da805314f42a68536801b012c592800d164200a432c8b1e806f2c8429f84b30682076422d402980be00a42fd8321063e0cc403b874480532c9c02f8029001a2c8458f80370096277c56782a906422c942ab856500b6120403b80ad027e1c3c0a386610582289427a405b8aae02b4247403780962c9403b800d164200dc28c80750a4d00de02589df164a155c56783210e861984512892309e900a62ab83210052017c01b80ad0fa900de02d8891001a2c840258557064200a42b280370902) (ReplayFast.packedGroup 6 0x14a2059cd33016505366a18b2100fe083a003c00703b9003600680dc80bf017c06e4007897e001c1c64037806e2caa03ac00700e9034e00380d28283001c1c8413b800e119a096c00709f5045e0038368822b12b4595410f8e9e2caa084c00705b5041e00381a281e703cc5954105959a2caa008c0070021012600380488207188c59540fd800e0c2a07dc00709c503de003865281e3001c12340ed869a2caa074c6f7165503661848b2a81ab06ec59540cf800e194a065c00704dd03265f48b2a818b279c59540a3904a2caa04fc0070b25024e4918b2a80e3277c595406193d22caa02ec8231655016e4508b1e806f2c94593800713be140c49185bf08c608d4431885910ba2ba40228265006e04f400e8b1e806f2c845748b2713be001c11a8acd0c820b641bc80bd119201843348b1e805f08b407d831c805312ac72c8e4506661ebc352884d1af60ee40bf8899095222e200ec13b11c5005612082ee801303141834007800e2c8c59280090de62c7a004c32109562c9402a86e1000e2c8c0228b2100ba36e46bd8d330316060426d87411116110c25b87a51a860ccc769855708fe005402d8cad094a079c2f88d8f077211c458f8cc1017e171c450802901da20940978e451cb2226431582cf04f605b40f88489044601c400484a9139e14dc2a38f23164e39646608b1f164212dc6a1839d1d2a16d40df86d50f2a024c72c8cc1163e2c8425b8d43003600742bd868b006e20d401740939112129c0518f510d2611ec79d88350a3a00da004c01508fe001c6dc8d331646011459087a5164a017402d8cad163e330401480ed0b8e062c26d8d43094a079c199839d164e1b84412812f154e2c8445084ab0f4a015476980f71d2a363c6a184a51af62c8425b83b91c8a18ac44c827b1d523ac4082818b0302136c3a0888b088617c423882cf02da07c424482231cb2182479186d50f2a024c79d84cf06e203a42c7836f094e1fec0bd800881273a546c784a51af60ee4722862b113209ec7548eb1020a0b3c0f884890daa05b41118e5901e20554351883480e32c8425b8d4300aa0ccc6bd8ed3029a1a64292823b038621e40df8f231d2a1b5407b8835006e3cec078405d963a016e19b8b1e80ab017c06e4037964e2b34074858f066900be79d80f080532ac424f400988ea028a003c0cf1642024c02686ad0aae032c1968b2508fe005458f86d10bb6159401482450b86001c004802f1142040c01b80c500e201541a0402f800e2c7c049804d00ba0054065832d0cfe155c2b2847f0bb61b440678b21060a1ab459380f7159a2c94370858f0df200bc0cd8339036e050202ac7f302cd00be08789990221001e049801501960cb436885570aca09142e18b1f009a017423f80290cfe176c067800d198202bc699838f01b22c8414683050d5a3c8c593800b1e760b7c2c480c9033203540cd838300aa0bbc226814901fa3b4c74a8e45009a1bd43668ea9095639643e78895061e0e8c58f8b21164a0d24058805b03b211543b6802f005a001a02dc5730fe61fbc1b7805b1b760dfc3798413020d016e74a8e451cb2350c66088bf1af63aa405986a500b621342448eb10fd61e540df809f092616cc1dc889881fb06dc43a83e90b1601f408180a505a6131c0af810881ab0134120833908d621d2067c0cb065a11fc00a86788127005423f8b27159a155c065832d164a1b84356809301ba25d40968b210da215940a081b70366100c08b81151332056a049c0cb065a11fc00a8679164e03540db855701960cb418283830d5a005423f80f706621b442ed85650cfe00a41f882450a8a02845908b25163e273c2e886e101fa1ad4062826d163a033c049841f0e66194207ecb21164a162c0fa8b1d008e25c407e841e82b72c7c4e782d082830a441f8412d865a19e206ac305002a11fc065832d0cfe155c3688565048a170c2a2802901aa0e0c31d40d581aa0054065832d08fe19fc19c854500520c142e8855707060df43b68401045d03661968b2505c223e447d8583069e1b442b2868f0281032e0658b1e80ab0c8407085d1060a155c006828d08fe015c128858100aa15aa02ecb25139e114419080e10aae0c141f085d10d5a11fc37080150cf214dc36885650bb62c9c2a38339067e091456682dd0d861e5c10f820102b6053c4da80fd00b9032e0658b2508fe1b8400a8579136e26d406c83210aae0c141f085370da215940ad8339048a0bf206cc0cb164a0e3c146847f002a036409681c5038e09141908557060a170c014828d00da0e0c31d415b851a14dc2b283f106860fa430f4071860a155c190838f051a005450f838300e218ec0a540cb963a0c3402640378aae0c8423f80150ce20c845148071147e290451c8b25163e005459087910ba62c9c06588c90d7e056c46788c916422c9437089cf006e2c944e786e112760f2a01bc96d0d621acc33e803682b70134146814b02b605940454071876601c417e41678dc222a459381b3159a032c529862d0c52045a0b2c15b00fa05942c0840482cb056c00a8165076a162c113859c82cb01f400685910afe162c10e841c82b709b400a8321066105567228e951cb21a940b6884d074607c430884890fd6129c0518f5102fe1a4a0a5c2b704fa07141f4412385aa2caa045cb23051a022a08cc6b50de61b6435c8b228203)))) (q (q (ReplayFast.packedGroup 6 0x14c023832107d611340084053964a2c7c00486f30006245c4e7806300e617ec0294073964e035c58f855708fe2c9400486f311420c840468003139e03f430b83d50a6e0fd42a383eb0b1e04441724063963a26d41e54053964a2c7c00180090de6245c4e785f5079600445928b1f00121bcc4d98b270006273c10288a10352035c04687a50b0a00bc12f4011871e0c142e8855708fe0c8458f800300a60fac0cd83fb07ce10041c08385070e034407d83c5045a018c0c680970185002658f8073164617ec190800908fe155c00883f0811b2c7c039804516460c840a2407580aa02ba039cb1d0456000a033ce590099016e02a8d7b0e7605bc6dd80451af60502024c04900060b5c58f4057888e144c0a8404d9c8a1242001c003164617ec0268057091a122c38280090e89015e0018b230bf6015c0e281c7013d015e0018b230bf6123c2ab402f8f7a1efc22b401b9d7a3afc213886c80072c9400186f3163d000e02280551af6000c1998d8f1982063c33d80b91161000e3d28b250baa015c001801b163e0e1c02d8321060a155c018819b06ce108200dc00300aa175402b805b1d52032c25581091d2a391472c86a5109a3ac408983331b1e3c8c5938d7b1da62c7c6608707031e1d3433d88cd081e16640bf80ad0746122400d837102b200bc58f805b0962199c21080a5008a03e2017c1bf0daa129c096401b964e3b4c79d87b50b120b7c3f5807303321e5440a8365037e199c36380748007015402d8ea9019612ac0848e951c8a3964352884d02260ccc6c78f231af63b4c058855f164a01542ea805700b63aa406584ab02123a547228e590d4a2134758811306420ccc6c78f23164e35ec7698371178e2a2c01780030032006c0218015163e330402980410a161c9c0c786ff0cf62334207859902fe02b41d1848902b211fc0188a2b02760d9c253822d0daa064c0df80f108920dbc2fd8133024100be59383711d52032c255805502123a547228e590d4a213475881130666363c7918d7b1da600bc28586ff163e3304333818f00cd00be5e38b2706e2157c02b8ea9019612ac0848e951c8a3964352884d1d62044c1908f23011a0afc7918e591d5201540848e950d4a21347588b2706e22f1c04685d50666363c6bd8ed319821c1c0c781810e8219ec466840f0b3205fc05683a3091205640d684550276077c25386d5037e2054258818d005d02c679d858905be01cc660850b031e1bfc33d88cd081e16640bf80ad074612240588b1f060a157c1908f231d522c9c76983870062066c08880d2816320540bd408d964a01542ea805b02123a541998d8f1d5235ec769845106ce1314660865d0e0e063c23681810e82019e33d84b1119a09640df8599074602b406f405781960c84026838f0baa08ec11e82370472090402b855f002a014c0338b2500aa08e411d80cb00ae157c00a8053048208dc11e84ab02123a547228e590d4a2134026811306420e3c1998d8f1e463aa45938d7b1da600ec0218b1f1982142c450818f0dfe19ec466840f0b3205fc1d1847f01c200c409c8149022215b409a84e501a617ec261843303663cec06b82ba80cf0ebc17c82bf0f860e0c0a480eb07fa2c7c2728bc70162058c0ea87f70e4d015e11c80cb0476090411b823d064201341c7805700a600542a7855b00ce05243b68411062e144c0a883af07be00ec0b485150a2e03da02bc04d164a0c841c7805706ce087422881750aae03840b540578472032c11d8241046e0c84026838f0baa3c8c02b808d164a249c11c80cb0476090411b823d009a0e3c01d8138811b0ebc00282f901821f0c1c183e1163e22840758111008a12ca02bc2371cb2044c1908e450baa2c9c083808d023e0dc402b845900c5047e02a8d7b0086142c37f82391d5212ac0848e951cb21a944268eb10666363c7698b1f1142047c20c8259037e0e8c660818f0cf6233412d80de81830be411c823b048208dc11e804d071e153c2ad81490eda1024060816482730c84182855701c20e0c3b2844d036a183206fc489027102362ea808f020e0c840268237075e023421d853d00c5032e06f8b25021226c4593847f019600442b6855707aa0ed431383210a760dd41f88a7f11f2170424d8b1e831f011439e412f8daa1e54166813a81bf2c7c5938a7f164a17ec08488d11142161432f85a5031e10cc2e0880301be2484097418f90ee2c9402a89b10aae0c145d185ef0bea2c9c46885d5009a04d438a832109720ac4015876513a2272c06b80d103420cba0c4c5d104a100ae274802b016b02d41be40078c2a001a016c01b005a0052080cea902021a944028279095620ea080cd7b086a0402018c451060a00c20c2c42d013610ba0c1c8bb045d05fe321816c82fb0c3c3c9870882170224220810a82f71a944268eb1037e182c45186151e46144409d41779a6612920b7cd8f030905ae1d780d10bed059e3d788b11b72002c2e54165887a22b2040cb1d00ee1ae42938080828334cc0c584db164212dc6a184a50c121cd200ac3210029040e1ad83e10205001e25080071e4616e423e413d8c2212ec09d413982b21b54253813a803b04e409e801c800f001c0a084fe825b001c09684fc8277001c09d84168053017c014414b82962c8a0afcacd1655013e0278b2a82b72c940d28b2a824b04945934155801a) (q (ReplayFast.packedGroup 6 0x257458f848500a6018c0ca82510d961afc2688315030a02d200ac0d7023a011a004cd3301dd001e06e832d0366240c397400581ba1104442809880073cec244888901d10006000804516422c9c06187a500062c7c450849b098218fc04040039cb200047918b27008a2c8402d80c3018a00d406b8d8f0e023cec2428053015617842ab832100be35ec199850b03da2c7c66088a1075219ec46682090d0a000c58f805b164e00040628053006a02ac19080c30aae035c2f084850092128c05184b908a20c142ac802a8007391425587a50f9e21cc05c8543110622c435286cb04a206641fc8ed301d63d3c38180510e2e0074098857a80032c7c000805d00121bcc0494001800a0c8474a80450e02001c6bd850b0dfe0ccc6c78d330316136c33d88cd041239143668b2111421bcc7918b27000208e411d8067048205f466080b91162113c0f88203004a155c0818f3b0af60274769813c8003001c19980451af6142c37f8d8f1a66062c26d867b119a001474a80670002363c0c584db0cf6350c0b388bf19810006227802503e23cec00280450e02001c6bd850b0dfe0ccc6c78d330316136c33d88cd041239143668e9500ce05f47918203004e155c0c68b210f4a06641fc8321164e228437980011d52273c2bd87170c2204ec25387eb1da61222000c0dd000a011438080071af6142c37f83331b1e34cc0c584db0cf623341048e450d9a3a54033817d1e46080c01381930aae063459087a503320fe419080bf0de62c9c7588001000a011438080071af6142c37f83331b1e34cc0c584db0cf623341048e450d9a3a54033817d1e46080c59087a5164e19a439387ef083208840978ed3037d00060388001002a03742ab83051e462c9c03e87291da6012c03c854700760e1c0014015827e005425886c701bd009659380550049005600c8014804f2c9c2ee822d0142009c24280550d95009e2ab8305164e177431e8049004a1aac270814700e2232405e85050f1a00560208014804b016c59380490182011459087a5146e28fc5128037068200bc05440058bba0374003804516421e9405f800500de08e40f2802701120fb43ad8433164e1ca4073814f08820fbc11680a5014200b406e8263008a2c8445086f3164e0004030813f004a00e401880dd012e1cfc0b0812b0c1a151c2ad80cd0a6100c626e84d708a20faa016c071028e04fc192402781ba001c022800504722c843d280bf00de009c06e8007008a00140448b210f4a02fc1f680310072028409f8324804f08b42ee400581ba0c84220800504e6011459087a5017e00c42ab802d01ba001c0228b21000a1bcc3d280bf01120fbc01389cf00b216ec06e823b0642110413985dd010e026c0ab85130d22060c306844d068900b60168142806303742208089021601a407f402781ba0c84220800504e6001c0228b210f4a02fc04483ef0bba0c140138059010e106c04d87730b76144c348851f077a113427c40278aae0c840228b2111421bcc0a18241033600c406e804516421e94053815d004e00f2018c031098901a60138336807b0f24054400581ba155c0038333008a350c6bd850b0dfe363c699818b09b619ec4668b210f4a02fc01d8cc1017222c401c803d0642110404483ef11421bcc7918b2700d2008400282e907020bec442856b07320f840cd85470a8a044429f87c90e5208dc0a4406981ba155c7228e590f9e1c040038d7b0a161bfc10486cd09561a9407a864306421a2c3ed8143057203f442c82cb0a8e1d0c2408069012903f634c8e590956391445087a5096e34cc1998d8f1af636e407e84cd113232b413d81f10386080c110812f1da606fa081c557060a0f8207ec4b71af636e40bb83b881f70c142ee841b0ee6026c3a840f980620f2a07bc3fd06c503d6321816c8007000c08140f380060a2201bc003006d03c6001815e809f000c02740138006004a03cc00300f1012e001804b165503b600180f481d7000c0eb40e9800604a206fc00302e1036e00180da816f000c05b40d98006056a06bc00309e50356001811481a7000c087402580060092067c00301e5032e00181048193000c21540c58006083201ac0030069030e00185be8183000c23740bb80061192058c0030585028e00180ec813f000c074409380060362048c00301a90236001825480eb000c1ee8b2a80e7000c1d840718006048a031c0030191018600180c480bb000c051405b8006024a02ac00300e1014e00180608093000c25e4047800613d2008c00309e10026001805c800f1d74001c00700060114590400780062c84591846880070124722805b011a330459280551af61c1c0c0873d0e8201d420785e50bda1b3418285d10aae11fc58f80090de6228419084ab1a86000c48b89cf1da639641c186a502fe190c0298f3b008e06241c78d8f0666042433d8e951e4621341d181f109121fac00884d3098a001c59280550006012458f8053008e11fc0c48009139e1bcc7698e4500b602346608d7b0e0e06043a08075081e12ac72c86a50c86042474a884d03e212242f285ed0d9a05fc79183a31b1e0e3c2c48f3b122e11341fa80cf0b8617ec05d83ff1b7232b469984b70a56045a003c55301c20afc01584550d16055c04183a107c610a4067863b0bea36e41ff87dd195a024403f8d571a6600a441a80068023) (ReplayFast.packedGroup 5 0xa6c155870b001200e409f82ff05c6069a004c0dd088201ac1af8547036618e416283d0800b0374000832d0022001c0048b1f16460a34120800d0d52110404485dd0092005c06e828d04820034354832d046e001429e854502920df41824017842a039c39483d707821394397836102860be40cb83f307061e3431d856700da24fc1e5400980022c8c06e800d010e054c11d809b010a039c14680590042006435484410bba0f5c36f8452800f00440038f2300520072003c04900220cb400381271192011c00b8008800f0cb40088009002200046dd8b23001a35ec660832d1e46007400b800701e60dc4061802b02de34cc077402b81ba3aa40008b231e463b4c72c81131d2a36ec0068d7b19821c1c0c086ff111601340be83a31c8a1f3c58f84ab051a1a9422780ad01d63ac42448125025e0ae408d81bf04321afc75f8427075e24ec07c4029998200a406e8e5902263a540008dbb164600346bd8cc10e0e060437f888b009a05f46c780831da60ccc0b7844f03e212241118027100a22643f0802b008602e2015ce5902263a546dd8b23001a35ec660870703021bfc445804d02fa3b4c0b7844f03e20ccc40288990fc2363c791800301e63aa475881bf084e1eac05c40299a6603ba013c12f1e45002606e80011646151c3a1801309020fa400a400781ba39640898e951b762c8c0068d7b19821c1c0c086ff111601340be8e450f9e363c76984ab065a0a3479d8009060a183c15b83830e7a0a6c155816f0d4a113c0758213088a17cc00380ed01720a5200ec00100223b4c66080491d2a39640898b23001a35ec0058dbb00e6011c24281791a861cf469980af016622fc026844f0c1205f40f883a3091200a40974017802a00047918049001201542878a2480130374591801307d239640898e951b7600346bd8cc10e0e060437f888b009a05f476983a31b1e002c09b80091a8605bc33d844f03e234cc24488bf005204ba00ac0dd1e4639640898e95000236ec591800d1af6330438381810dfe222c026817d1da60e8c6c7828d0016183c6a1873d02de19ec22781f1091204bc0148d33117d004619688fb11f22f6c4818905002203740008b1f16460034067828d08821aa400a804f01a6020406580c8802b1774024802b002a0ae40aa82170422005c11c823707ae0f4c120808f043a01b418a82bf081a12d402b80f6802b0f4431c848504a2009a008c07501aa17740248015003a05cc0084027963e12140298063032a1b2c35f84d1004d00ae02485dd163e01cc023848500a60c140ca82510d7e009e07d81fe804b1a943e7889502fa0e8c0568489016e213417980da803b))) (q (ReplayFast.packedGroup 4 0x3ac42448223004e04040df801b00fd002600286b50a41001e02d8b270bba0c840028b1f000e002435a8521013e03740008b2304722c7c228828d01c20ebc14e840d05f20e9c3fa821d029617e42f980d10205002606e800500022c7c0038b23021a02241468009007e00cc1dd8102801303740008b23051a0adc10e821b000a2c7c11b8239075e0a7417c87f50a420244378808d00120e9c1c980f10176102a004c0dd00020be4591828d056e0aac03b808b001217cc00786ab0022032c0644011880e111c2ab8483039a13aa004c0dd00022c8c58f8077023204fa003c001000a001c06e8b23001a2c7c146805506ba022410a8433042e0ae45128579127e15a2003c0dd00022c8c006828d042e01dc0028b1f0af2002400380dd00022c8c58f8009060a00341468089042a00141de83cd0d860eec0404007802203740008b23001a0a342ab82b70536001c07386a901021c2c01c818680231aac29380650021002606e8001164601dc35a80c70a4e0022008c49d027d002606e8001164601dc00283290aae0c141288195013e14842288407013602d2002c05b0aae001459340078bf20aac2bb400581ba0cb40008b23001a0a3400880070112001411c875b00de0fb410c843300f60374591800d051a022410c82b901ce01dc354844103ca) (q (ReplayFast.packedGroup 3 0xc06e8001163e001c02d800516460a34153860f00461144190855d00860afc1888b27002601cc09b83e880072c9c00080071d2a3b4c58f800501b2391402d8579136a32b437a8dbb164600346bd8cc10e0e06043a0888b0d9a002422889cf00ce12ac190800b02fa39647548dbb164600346bd8cc10e0e06043a0888b163e3cec0708b271e460e8c03c80e301ca1fec0a680ad004a007c0014009800a2c7c003805b01b2002400a8b26801703740038001163e001406c8e450dea36ec591800d1af6330438381810e7a1d0444586cd1d2a019c0be8e591a86016c2bc89b5195a3b4c00580b11d52363c0b7844f015a) (ReplayFast.packedGroup 0 0x164a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002040000040200000000000000008900480a00000a4100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002040000040200000000000000008900480a00000a4100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002040000040200000000000000008900480a00000a4100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 50, 53, 55, 77, 79, 87, 90, 100, 103, 107, 173, 182, 206, 213, 234, 250] 0x4000400002040000040200000000000000008900480a00000a4100040000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)

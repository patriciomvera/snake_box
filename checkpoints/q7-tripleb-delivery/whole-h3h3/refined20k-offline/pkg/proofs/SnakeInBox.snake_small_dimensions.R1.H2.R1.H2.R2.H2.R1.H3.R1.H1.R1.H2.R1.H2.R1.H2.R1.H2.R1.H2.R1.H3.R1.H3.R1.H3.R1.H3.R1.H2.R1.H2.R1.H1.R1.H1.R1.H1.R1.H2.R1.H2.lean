import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c31847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1111d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7c881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d452835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0xde1b435863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa25449815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x16e2cc53837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c51863)) (.fork (leaf 0x11018f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a17b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x123896))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x73066)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44a835) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10315d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d2394718c5)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1942a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x104139) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11218f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d875) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b43584b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45588d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d18f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xca18c22825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7e881)) (.fork (leaf 0x17a2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5d03a)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39471865)) (.fork (leaf 0x14224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132c5bb415f9f7e057c7e0430d93a20c32194c4190a750c9e78a83c71e2d0c967c68f8f151a2a3c0a7432182562daa055c0ab0cce2daa18fcee91df90c767a8815d1ea50c067f0830086371064299430d917e0b12184c83716dd0c0e45f89bc85ab0b547f5430185aa3fa2171c2e316e10bfe53d8a7917090bce58d8b1317090bc62a3853a85df14ec5e7853085db2c6c4348b4c85d72dd45368c4714e10ba62a3853485cf1534117853685c70e4c5eb839485c32db427b827685bf3e342498f8e85bb3f542af8fd685b708bc29e42d991be30dc46e42d59fca05847f342d384b22b8a166c71b16e90b2e45f82a6840b08145b642c593ee26f2161c925124e2e12159c8ad16e90abe22c8bd708b5081e0c684ef040d0aae48b8c3712290aa62418bdd09090a9e4a989ef13850a763d98b210ff10a4e4ac8146851f1ecc5bc42898a6a2de2143c14f04ae227c48e428588aa1174036848f02910a0e5b6818d09de069a140c18d08f909fe0ba827d878a0f040a4427b957609de0ff8b6c84e72be45548b4084e3002455a8b1b169909be5bc8af31626099a136c82104ad09a648c8c331239099e5758b7884b3285450b814684af24a4491814e84ab17cc49488e284a7104c29e4251825e04c40a4424f86ee0dd40a2424d86e60dc40a2424ba00e405a0d4c1a91cc1091e0d48e5e848b06a472e42438352396a120c1a91cb105be0b78d7a847b05bc6bc423982de35da114c16f1ae9088e0b78d72832f065c6b6421d832e35aa10dc1971ad107e60cb8d6683eb065c6b2419b8336353a0f9c19b1a9907c60cd8d4a83df066c6a441ed8336351a0f5c00b1a7d06960d28cec83d3069467541e7834a33a20f2c1a519cd03f607e8ccc833f067c65e41d5833e32ea0d0c1a1195d06560d08cac82ff327c0bf81951921074e0bf8c8c83a32d9418d41cf937630ec4df41cd92a627bc4dc41c58d921b2c5c241c1912629f445d4125824a2daa0dfce73115a39d20d4ce550002395a0d3c1fb16d906465b2818f0321068e043807e833b33146638097812e2dc20cdcd4302ae35120cbcd611ac6063e5b6818f0e422dd20c0cd511772354a0b7cd6f02b635c20b4cd2f1a5a2ec4682400b99e2002c0cc81a51a5205a466e8ced19fa002c0d280fd1a5205a46958d111a26341467c8ceb034e336a0b4cd1b1a32334c5d58cd4801706a40df81a519de066467081a319a2067c661819d02de06040cb819b02d2002c80a901318a5002e0058c6082d305a4637419b833631e20cbc197190d06060c08c9682df05bc653419d833a32d20dfccf11a0106a60d2819901fa345468b8d0519e233f46768cdf034f33346628ba3198d05fe0bf8c7b02a631f20bfc17f18fd0696671815919c9066607e81a3199d03f60d281a7033206540bf8ca11946326c6478c91191631fc07e8c7c834f068465841a5833e32fa0d1c1a30342067465941a3833e33020d0cca9000632aa0cfccb702aa32e20cec16f033232920b7c18102de32520c0c197030232120cbc19b032e31da0cdc19b033a404c8088c50833b002c62f419b82d231b20ccc16f032a324a0b7c18102de320a0c0c197030231d20cbc197033240448078c4e8333002c62e419782d231aa0cac16f02fe32020b7c18102de31ca0c0c181032a403c8068c4c832b002c62d418182d231a20bfc16f18e205fc0c0900b201231220c0c00b18ad05fe0b48c6482df05bc0bf900d2016312a0bfc00b18b105be633816996ca318a005cb6118a900260048bfb0015058e0048bf9001505860048bf70015057e0048bf5001505760048be90015001e0048bd5001500160028b95000d056e0028b93000d05660028b91000d000e0028b8f000d00060008b8d0005055e0008b8b000505560008b890005054e0008b870005053e5b38b63170105265b28b6116fd051e5b18b6716f905165b08b6516f5050e0058b57001104fe5a3800a827b2b24005413b958a002a09cca03001504b64598006823f220c001411d90fe000a08cc87b0015045e3988006822b1bbc001410d8cee001a084c66d000d041e3358006820b18cc00141018c3e001a07fc5df000503f62ed800281f7000c2e6800081db000c2e5800081d3000c2e48000819f000c2e38000819b000c2e280008197000c2e18000818700242dd800a818316b400440bf8b52002205ec59d001102ee2cd80088173162c00440b78a06002205ac40d001102ce20580088163102400440af880a0022056c3370009029e199800481370cc40024099865e001204ac32b0009024e194800481070c94002408185e6000203ec2f1000101ee177800080f30ba4000407785ba002203ac1a7000901c60d2800480df068c002406d83420012035c19f000901a60ce800480cf066c002406583320012031c197000901860ca800480bf057c000405d82ba000202dc159000101560ab80008093030c0024045817e0012021c0bd0009010605d8004807b02e40024037816e0012019c0b5000900c603c8000805f01c4002402d80d60012015c069000900a60328004804f018c0024025805a0002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x34c40f641b7836e36021fbcd1d049733cc6834195991606520f4cc890329069612581a503d23ff20d2c1a52009092e12583f703d23fea1fbc1a52005057e0af8fbd07ee3eca0afc15f1f8d102e2058fbb07ee3ec2205c15f1f89091e1238fb907ee3eba123c15f1f85091612284031e9d091618e8f5a8487090c2018f4c84870c747ac42398472100c7a44239863a3d52114c229047206fc73f4239880e3a32114c4051d35086e10d8229037e39f2114c4071d15086e2028e9883ff07fc10d81bf1cf5086e2038e8883ff101474b41f983f207fc0df8e7883ff101c74341f9880a3a520d4c1a903f2111472241f98812394a0f7c24703de111472141ef881239420f2c24503ca111472041e58812393a0eac24303aa111471f41d5881239320e9c1d3047206846ac821a83a706dc6c2419d833a08a40fc81ef1aad06760db8d82832b07940ff819d03aa06540e9840a87ff3ed42198fb6875b28041ff8b6a8147055405183ac82cb055c0dc818702c913c600088c7114e221a03fc155010a01fa218cb750ae610c2188c0010621139e0aa80c7014601fa1c1c83116dd0ca65bc854706510ba61748b78865f055c19742ed89220e0a004c00905d9070600281c089c70edc5ee83b889bf0eec5d483b489ab076c5da81dc818b056406244d38a722de2268c53b16f111f623e8b74871f0e3c5b844cf8002221a266ca6d16e9132e53a8b74898f29bc5ba44bf82c22ce225cc005117512de5358b74896b058c2d344b1906e2dba255c83316dd09c64fa827085eb000417a440f82ae05921c6c38d16e10e461c88b7087270e4c5b84397872e2dc20aec15d081d12a60ad8732894f055403f403582a600d2100c20116d90ce60028338890f121c5ba4485890a2dd20fec1fd16d912960018072893f134c5bb449d899a2dda24dc4d116ed12660ab86fa85cb001c172449789aa2dda24ac1631681120e5758b78890300245a6447f95c62de223cc83916dd11de5748b7888eb2b945bc412382462daa090c12116d511ce2998b7888e31acc5b5446f82aa18ea235c6af16d511a63588b6a88cb20d45b741f190622dba0f3c0090b6906860f881e71a6e34e46978d2d02d204dc68c8d1f1a1233c40d041e788ca079c67881a11a1633cc0f281ff033a07540ca840b03a632245cc8c8a88cb079c6828d0919e206821a8cf1506a23c5a231c33b067a0512230cb6d0372061c0d34459937230e44df443596ee10d4268445393ee22fc48e4207883a0512014c02f0052081a093c12716d5102e2058c9c85bb0b747ed445185ba3f620f3c1e71a4906760ce8cc883ff07fc66b444f9bfe203c700444d85a20ffc3568122889327cc5b544459c760b4471c44439c1a37fc5e98e0088773b144958ec681e303c45d780ee886b232c4dc4433957613c45ba4431862e121a02dc05b00aa069a02cc0590c222daa215c9e9137110a61f48293039d080e1018b6c881b0b4442f8b6d16d613ec02b81a687bf06245b643cd95f22bcc5c242d196de0f341688b6c879b21ac5b542ef8cca1aba0f5c2ef16f1066e1ef8b70833313ec1e6419782a617920c0c48d055d05be38a88090ff904ae5b58125175204aa07ec3c3077e2e0a005c181081a05bc0cb819f1abe066c0058cf101fa33e40f581691a19002e0f5816903323444693800b1a8110360db8d888303366c6cc840d0302362a206c19f1ab6087411e81f3836e361a0cfc1f3081a079c693819f0332344a206cd3d03ce348c68c8d1b1a7634bc5d98d2c83cf067c6878cf1034305fc67a419f82fe03f467d417f83ce1034214819f0342102c0bf4429833a332a206c1ff19b1102e2058b6b1932184464d440b9932016464d44099c8e001c72444079d02001474144059d1e232c748440388062dac7a383ff1e89100e7a28a011e8d0fde7d583871f5907a67fb81631ff106967ff80092001066607e8cff034a07fc0cc8cdc81fb07a41fb819d01f90fde0ff8cda836f35f46bf81b716ed06fe73a81bf16ea0c6473943f3811e2dc21f8c41105090fbe5b684ef07d609f41f6c1850412080a1f5cb6d041a012c13b41ff99a602ac66a41fb96da07ec03181fe87bb05640a4431186220cec17a43d99016202412b43d587a6208c16143d3904a20a412b43d18a6e2de2049c3b101260eda1e6c31708f90f2e39f8b6e845b08ac1168144875f05cc10481de875b08b403f405980b22db21d5c4dd083611521d3c48f092205221d1c431085e05121cfc4d909c22e0a083cb6b0d62041c357439b8a8e106429e4399851a05221cac09101e10e2e7c68a811f1d0e261308b9f04c90e1e26f8b76870705d4157433f867e13421bfcb7709a62f7c266437d96ea0c3c2478487177e1202174c36b05d10dee4f489f517090b6e2bb82da86f3256c4dc43718f321e745c2436780c60522149c95b05250d86461814686bf256446189ba86af256c4dd42dd85ba2dc219ac4ed06690d565b7885f0f6620da1a9c84d10650d464d589a5029d0d3e5de8200869b206c5c2434b96ea2284175834395062a1c5c243419b6e3732148cdff0522380219ac31706b50bc65ba871b066904a60948b6a823f104c178411d823a047c46f433793a20c0a08bcb7516421c543fc88010cbe045c19acb7516420964199ca6f186629ca198c73b065f1c0437d432d96ee132c5f684ce8657)) (q (ReplayFast.packedGroup 6 0x76401581de85670c64159465b81ee2e5c07a465583fa2f1c102465396ee13dc0dd832a8ca337fc1528e008c9f2dc4048855d071919365bc87b3164611fa325cd2f0d8234b20bfcb711dda0c9c0bf46498b622824199464796de1ecc5b7835510be30744184645831a080a307c55d0c1d187e1ff8f870c3e160428684030c7b0b5428583010c79190e3fd8c210ff114565ba833311560bfc55a84b689472a042518b74801705ec28a800b0c2e3672005c1d3001519065bb8f5d083e3d7a0bdcd5102f6354a1ffc3ff16ed17fe2ff8b708c7b3fd40d2463b96ea0c5c276847c8c7300e426e863782f2076231acadf15b612da0ccc19916e9047e5bc8573023d18ce54e8a9b029d16961f283e7170502c610485a4815f02c405783b68b9b18642e681488c630c3c1e084de826f34bc09b8d2c80a7014c01ac03900690406238810108d518be591857f07750c4e17c8312825b238409688de86270c4c17a43e3815a0f8c0a4462d874e0aa229fc5650a7e14f2315c6c50d862e1224ec4dd093918a623e8485061e189e03881488bc73b9477d8f0d0bc5189612b814f1126239a2fdc5fb11cd188e26b8b828c433e1c2c085df0c3f3e547cb82df1ef63e02307c0910c1d12465ba818509220aa20f4c18f100106766ff88191c0105fe77a8f091e3905a60bf8169033906560f4803f032918767528eb88c3736c43cb8db28c332dc404683c505c5185e6d882111b650f5e78a83d71e2d18560a4859700760782309cf6f1f0108f640e814e83e707cc11e46119bae377a307c17904bd18362a4853c8c1304a404982508c0f37fc40e8e008c0705e422d4601813a03122ffce6305fa39922fec2f90289177679c858d1e75123624685dc8bc7153c2c285551e62156412185e28bdf201c2f745fb980223920a8c8090b9d052e6978d2d029605440a445f78932051a27cc4f903cd17be4068b848bcf3c3479045e59e423cc22f1c56b1eca177c7b985e19f0a3e520cdc19b0291177e2c1840305aa142c0f98301047917762458b828bb7202c0a745d99bbe37ca2ebcb7709ba0dfa2eac5f5154a237a2e9c4f70655174621984f71229173e38a880083c3076c5db81e08b9b2dc417d83c1072d161e12b88170b0d172e0f88c1d0961172615c84b08b8f06cc0a2433386662dd22e2c73d0e76051a2e1c5ed032d0e5601c83948b8305ac0c4840e8b7f042408684708b7b053c12b88a1123d16ee4e389cf05fd16e65058a0d028d16de32c880b0b6b200c60d87fe8abf157c2a384768427084c10b827c8b67051411681648b6329f453f814e8b5f0b44258434f96da0d3c13b45ad8a9a157c23a42078836081a1cac2b5072916ae5908b748b532dc42cd8597011a0b8a2d3c31505e9047e08f8b788b4b05d40ef45a385c6166c0ef42e785ce2de22d0c237046a05122cfc2f905e9167642d883f0961166e104820d04f90b0616084b08b33061c20741d783ae2f0c0ec4597841208340a4459581220e3a2c9c2b502d607622c6c3e916e1162e0488b708b13284450981468b0f0b0c40882568b0b3c8479183271e123bac77a45138eb21d4c23c427396ea12342b4848682c7273c0b1885704e503ce07c8ba101e5141e7b68f7e84733d8479e82388a0b3c6479545039de23c2a280cef11e0913f67658ee089e73a8475a44099d423aea202c409080911167028e18880f088c6f743f79bb637ba1a4cddb1be901ce0398dcc836f06dc6d443319b1e36a2120c1b71b4507e66c78da283ab06fc2228ecc837f06fc2038eb6837f06fc0ea81f9048239aa0dfc1bf1d45075619881d50a0e38c2198c2f10a0a386a178c2dd0a06381a16ec2230a0237c2111c22309fa3772111c07309e6373a039c1f5044636e2026c0190036000c5b58251009a04a41a4807283eb06dc0fa8da483470554008824d034506de0f681b71b210b5e07480cd05e1092e0ab8a130f760cc20c9c2d7032505fe0bf8512833b05fc68f819d07ee34d20f6c17f03da092c690415f82be0b72284c50905b914360af850c8b07142428645819f163e6a2bdcf891f3515c67c58f988ad73e247cc45679ece3de22accf671eed155679a82448a9f3c4c793454b9e223c9a2a0cf131e4914ee7888f248a733ba477f45379d823b5a29acec31dad14ce7618ed88a6308a475641a99c4a06a2297ce27035114ae6fe8e108a4337ec708451b9bfa384a28bcdd51bcd002e0058dc48a2b002c6e145139a3e07b20bfc51302fe33da289ccf31a1506967f781a4847b3fb40d2421d9fde3fca0f9cfed1fe5067e0cf8dac83a7067c6d5400b833e002c6d741a183a6364a0cfc51303e608f410e81a1033e3572289c1d31b2d14460e98d94834b3fc40d242d59fc60b5216ecfd305b914367e882dc88a33f3c228450b9f9a11420afcfa902bd14267d3815e88173e9420544039f46102a123cfa1048d09167a1824484873d04121431d9e7e0c742018f4a863b0c747ab44459d66101e0df8e9e845339c4114421b9cde086a0ffce6d03fd101673481f8837f090420284071cce06fc73b4407880e3a12202c4051d2506a671b81a883df38d40f741e59c660792204ce2f03a909062838241081238b42228e3c8813102472545079c2e141670185039bda14066ec84fd9b9613ce6da82239b4207d60db8d8c83db34cc0ce41b787ee06dc11181f51aaa) (ReplayFast.packedGroup 6 0x6ac2e04415882a0c542cf41a3801a068a01ac0510069015625780548623106c1b482f90621195632a8b6c8c7f1e8c31f865708dd172e2e58b6e8d771e9c37f873b09310cc628883308d732c8c23b46b7884a109c0a246b588462dd2359cf310485131e5ba8a7d1146131a093cb6b024e2e6c09441ad8aaa156201ac0c9035a00d2358c38b16e901ce0fa80730682185c6ce466d9e3a0c763368f2d06391abe426869e86e336c41b88db28d4b007c00e801705160e620a5c01f003a052a351c85f16d51a7e2328c270955179678685e5048514167628be11d8d08e628282388d272dac1fd80570251188e1b58b708c430dac5b84361918a0d82269cb7908e62f9c269460196de216442184b08bd32dac4fb846a814f029c0a4426584be010413243e39e2a0f8c78b45a79bd6113c6f98e088b27341431043ed87da2db2291c03b041a078a1ccc2510c010a2e1458398890b153429e409588fa025424244c392a225540a343f18aba0bec1f844bd89b6188a221ce0f088637ac6f944a792a627cc22c4493884a169a0cbc5e9032d06760ce8607029d0f7e25e84b304ed0af617c816701e507de05284a682cf031c064814480ab124c2568b7502922a3402a413f8cd63dca02ec31709bd001e0b5869f0a4e1464291850f16de001c3d981670a5207dc0b380070a1e148c28c85290a4e130c5b882bd06962dbc3d981b3081e1a6c0ab829307be2dd40c781b3118a254c5698adb16de26f41d683b7077622b40418635086604fc02e8b6b13d6167424a82fe857b024434641f783ee164c5b78693057a2dc2349cb6f09561a4c2e245938366137422d84ad095e052401d85928d0f13dc0d341f782ae2dbc5b8869503ee1a1c15ec091057912564248aa3092901760c780ab01520174348c7f90d220522261c69f0a4e143c00381570d462dbc29385190a1e001c3d984c28d47051c462869b1375130e22c83ad039e27bc34083b7012e130a34fc5270a1e001c1af869b8b161a0234cc09116e11a5e5ba84ef08f916ae5ba84ef090912862508a8116e9059e293850f000e16ac0b3469596e20bec1a5469388b21a4c055846f012e1a040e74693875a27bc1db412382422ebc091468193a60e4a2d5cadf039e274c5b880910725130e055846e876b0edc5ec83b486972dc41cb8ba10721059e0b380070a1e149c1a5435385f605221a5c15716e210a45b88091072507de0d984dd02da0abc2078067029200ec0ee859716d9059e003850f0a4e059c5698b71118a26ec4e980910725061e5b785c506a5059e00385190a52149c29181670f662dba05bc0cf019602dc5b7416796de06cc0b5840f031e059c4a98adb07be2dd426388ad09be0ed45b580ab16da05940b7c85f0ff1059e2078aef0b562db20a6c9d31375001e0038b70816f21142e284aa80ef1a045b640638f662c84577405d82fa2db202ac003029d001e03184c309ba02442c785910a1e148c294816700aa000c219815716de1eac03b818f16da13a427781f7030e16ac5ba88bf01fa001c02e85cb016e058c323814d10c211642158b6b0696113405587fd02de176a02ec05d056101de207816c80ab1a4c02a825f04c201dc3418b6c8d2705ac207416784fa2db40be8167081d133e45484ce8d0713a407e40b796de2114343406389ba02442c785910a1e148c2948063099202da15ec84502e20af233ecb6d04022e6c10140b78d2619f45b7803b044219dc5b787ab016e00ec02a81dd06aa2dac5b787ab0d22172a33ec67d04fa103c341469382d6103c130825f00ca0ae413e8b6f06aa2dac3d983090d230b441f5468d82d61a2e15a825e844b27444dd42218442089407e40b796de02dc258803b0ced018e0d9849a80bb017402a831903be018c13e42bd857a097a05bc2d1040502d605a80b717051a265b782d10f66172a343cb6f15c20a4c39e84aa8d0b274c1c7468382fa2db22d5c1890b5512e654884b88d03012c33fc2c9034d19f60b3827c8cf7282458f8aee8cf312c416882048cef211442581da8ceb0c241688276844f2c8423f421f9b6236cc10f8227029119ce0ec806903b519c645f89d1137919be12f806b04c504ce099813517050c6e0568148808b2de42a3831a807b011401e825c85a72de459082d287d30fa445f89c08c4305a40f681371a310e365b88621071919065b880910c9e1574310cbe3071d178e2a6838e8bbb27dc4dc43ff87fe18820d0c3ff0bba190476a8ee71d9e178a0bdc17b1b3e2db46c586170342369c6dd45df87fe177a284c3ff0a1115562ee8554847319042ee8238848f0ffc123431d8bba0c72288c17b0a2110162ff840483ff17fc0ff421b8bfe086a298c5ff0a61074e0bd81d2836f05ec0d04195832a05ec0db419f82f6067a0dfc17b0bfe06540df440782f6065420342dd82f6065416e41d5832a05ec2ff81d51dc109060ca817b04810bc60ca817b05e23862039c17b032a01ca0fac17b032a07d20f6c17b032a07b20b4c17b032a05a2111c17b032a088c6fa45178016145a2c1c3ff0b05057e1ff815e8a1b0ffc286440b87fe102a201c3ff0805159e32085668ab319042ac42438bba090a122c5dd1e6e0912336c6411ec519ae3208f648cd3278c24a42fd85fa2dc207cc131007603e20c5c18b081d199e4ad89b88cc70c541d8466182920e9c17d84568633))) (q (q (ReplayFast.packedGroup 6 0x19940b74305860a0bd2092c2510249022604480a285e30bc42024755811e03122f8c5f11f191d465428f8e8bc303fc0a344d38a8e134a1a4c56b0bc10d061a083488e9f3dbc30f430188060c02172c2b1058e0b92023c047029107760ef8b9703b905ee0bd870e8d071a0c38747139da21c4a38fc85f0cc506fe5b68d9f0c2e06fa053c0a7077512be1be861488a30c3c26f41f3863a3e547b784031f02057c7c882d503e5050669781411a590c060af824705aa114410e83010349117622e8bb708ad068621d81a0888b111420243dd810e07da192cf8d1f1e0c9425784ad07b9048e0918b6a87a706ac1e9438b9f0a187c2c08f6f1ed60e2c38f474b90be20c2363c20b0d8d1d261148f84888b0fdc22247479f0a090c09f474585661b923a1c56505111cce6c58b6d1b3e185c39947419d721cd233cc2b90cf11cfe01c81448e7338840f746638f3e211c258424f8ae605141278662814f1b6c01780a68e6f36ec38747359d9e1c4a0e2c1c50b61079670481e48e6707e41a04731846208cc0a2403f807e237a0f2ceb91c3a079475245f18be23e3a38ac71514fe1c2440484a884c309845da82628e5f0d046f041d1856607421fbc34107ed07ce0f982470e5b1144180472b9d4e3ae2394cecf0e263bd2002c719000a06720d0cf011bee184471081ef0c5237cc70485351d7a387476981e50e163a9429c8eb903411c1e0f28de11c3a37ac2d38df30e0d1c9e784866c8e4b38740f24723868237846f947219e1a153c2c281ad0d6615ac09f8f850e3f3e5438ec4030a1900b6106802d09a917862f085de8be312b42578148892717c4470437586ea124a363c2b103b5049e04f81268b330b1c09243d3846a1662136c3d304d9132e58b84ca824702a409144fd89e613f2207c12316d5102e0b8840e81bb102c28640d981ba0362240c9fd0901036606c81d882d705ac36347199bfe0a8470047178e2a0cca197c71b065d1c065428a8b17091b4e04f85968d93246c602891e8a172dd47bd8f810da5110e285830087ff110c1ff40738e0233c4039461f8886187a0d0c6c9088606822efc4430bbd13f636484fc8a731b2429c431f8d920c7a0caccf10329101e6788701080d0b76678870105b90906678824085e333c438082f082d333c40b443418e020d02111c70119e2088a28bc7010a2d002e380800b1baa37a216ac44305a90c0622183008e271b2477247118e02374a387c7011ba11c2e3648ee6855b0ab410581de8c7b05e42a4845e896f1c6c25b44d193f60f56305891484db0f5413682c288e72de42688bd108e5176e40485da83ab05e42a48454837f1c043648cf1037e13f428281d48a1b110c286863c8c670a446f544a18942056431947079c16375c1fb46cf86d61b3a34bc57d0d2d1c163808cf10482185c1a0470388ee3114367444b815a01d40a441e787f2079a223c44708960e3a251c179094514162828eb08887110c5ba8fdd165a3f7a221cfdd0afe3f7a152cdf90885085616884b08427084c10a80fc85430a9415081488b3305b42cc47019b8e372437dc7b516dd1be609f8f848def231c46481468b8f2de420c8b790aee0ba20dac1b50b8d1bd622284048de7140411c459387722eb41dd41f599e22dac68d813703e905960b8816483db33c40f685928de318a475e40458a8e10640228bd109a1180e26e860285cf15dc1b5854d05122fcc173464b8f4e1ea40a341ed83da05a43258d1a8dc700fc472428582920bec142435382621b8a19cc35304fa0ce40a446ef878a027c2714339874e0ce2376c1e51c123872375c9d3039d1ba61b481448dcf0dac36546e587622f8c1d946cb84fa18c41db809f02910e5e0b6845480870e3c021839683cb1b2c0f244058d9610120f7c6cb03dd14be365852e83531b2c0d441bf8d9606fa0eac6cb03a90c1e18382f487ff3dec5ba82291f0a0ffc2c08f6f0bbe3dac1c58f948a8b2dd418b843100ce11f225ac54509691b8e01d80f286df0dbc5b846e196ee108c24d46df96ee104436ec4dd093512260c684888db70eec01b83b08db30dbc0e7437796f2254c23f407f84660ddc052807e8c233834221844f0c210b362b982cc8daf2dac02b812a8947157412f44a18942128c0a4441f883e2dda36acdb10f3636ca266cb75096e310c26646d39f223e4c1c58f6b0a0d01567c68f8f151e0152368c841109e2e12352c005029d13b627684888117022c352469796ea063434b44998e361262367c21908fd1b362b0854709051b2e71582b91c51067e0cf8d9f1b4d1b2676e8edb06de2dc202acf8d00aa3e3a2fbc5890bed1b1e115842703151b165e6825c8d87199408046c193a61a0404c838e85032dd42ba828080a706d402941a382ce068a35fcb6d035e069a35ec20f04162e0a341cd8b066236ec6de86171b3a07e2335cb270901195e048825e84330dbc5b84215842a086413e45ff92a627cc4dc455b8ab612d2295cb07097d146e295851b1bfe38046fb8bd31bd5159e1b784588ab313d434145558aaa159a122c2450acd07fe122855883cb07940ff41d383a636fa0cfc19f1b81159e3358566845319ac7ba421b843617fc1148eae8c93086c755462984363aa2121cf33048517063148b748733007c1cc40f78262059c07b459f8c922dd22cacb710aba1652029c0c900a516762ce8b6e8837) (ReplayFast.packedGroup 6 0x2e8417a8b6f02ce19f40fb818f028a054c01182930d76135217ac2c516d50a5e5b88b6d0002149c287852906960f1445f800704e22dac4fb89bd13a602441c7427182ce00d41ee8144816b001c0a24001852e00045ba837500022fcc2c8858f0a32143c29380b5052e2dc403d84bb098213241a5847d090e019c5ba8b6d04fa084c5b787ab007619dc258806b85a2217c1f78b6a800316442c785190a1e149c05a829716de1eac5b8800100f613042648b6d00d60eb44fb89ef0db60ec41dd8b6b015602a41e082130cfa2c840c787f905a20fbc1f581490f3a0eac5048271066501ae4658b71137a274c048838e80032fcc5b7850f0a4e02d414b834b16e22db418387ab0ab22fcc5b7850f0a4e0a5c2c8858f06962dc45b681af00020c1c1cc895b05ea0f1445f83c3062a0acc2e283af086612cc1ce8635007604540a4814700d603fc5b589f70ba1156625581f1108a1b740d783c3078a2dbc2c7859117e612cc1ce803b029201ac351427194f209c2226c9e913790ebe5b686dc873b12cc363855887330e641c7809116e10e664e981ce85cb13dc36e42cb95fa0b2a14bcb7105f10a561cc8295052e2e0a165c9530cf509c653d88bf15fa2dbc3d5822104c216ec4de849506f509865b7883f10b212c2110c86104e101ae0d7859709360774274855900d604cc17240b596e202d404840b98b9617241d740b596e2149c28785190a52163c2c88bf304c202d45b882f8816b0e3c020839113a61ee445f82cb15b62b841e0869113a60f0445f826101720e741d082b50cde052411089bd13ee2dac1288b6d16d600ec0d7804b089a103c25285cb058e02d401646918d220bd23decb6d035e13dc3ca47bb856a00ec07847b993a6073a348c4c1099226f45b68597075a27dc1d88b6b015602a433e818f00ca1a42285c17907550c067bd8f711f02142c7cb83008f1f1e3c5bc446196da13dc02b8460818b023434040b3872602cc06245458a222db46cf8da70a891ed66ef8df90c211ec600e8017013e09f41db4041809201041c847af86d20c5426f47ad878a027c09780c48d2f13740bc8597035e07722fbc4dd0161154e06685f6853f154c14f468b8b8219f2212cb75062a109434b450d880614322d8cb6d040602542cb4405841a00ec0f041c596d616c40e2860508d1049e5b5812f024d03962028f8c81c7038c07281d8810b021434547a985f6165a3d3cb6b1a3604dc12047a388220e9c301422d840e08b23d0c8130b0d1a9e5bb841109de127a27ece9d09f9048605586a70241089e5bc87b3044d1e7603080690cf91e6e3d9847e86ef2de458f83768f3308641e0834a8f2f09f41a54639856a18e23cac20d009e0d3a3c9c8ab13f6245216ecd0516d6346c09b82dc8e173df43858b748f231bec2e5478f8aea0a223afc5c50ebd1a2e0bc868a8933096424c42a385a20a8a3c6c22f1bd51e2e18f853a89032c94240478980a60512224c057089111861648460845711a408381c482cb08ac0b2422d828a08b40b246b996f21ecc35c45ab96ea06342d54787835e1b7a036c06d04b90a7e14f825c8f0b001c231478385920a0a36ec1af0db91e064f984588ee306ec3b8407180ce01c433e42a3831e069a14fc2a3053e052220dc2310835151630b873682bb2dd42b9854482472dac02b82c9024504d609a815c8eff3e7c201477d830a16aa3bdc7fb184e1ff231dcb750ae618ea2b7c22f0aee0a220e2ca7914f607120f3c56f03cd1de602c805708d51dde118823308c51dd62ba84888ee7211432584aa85df217c177412596d607ec092440b837208c40c4840a82472dac1fd81228ea31d447c64771837205123afc7ab108a12aa23ac477188e11d23a1c8470955096e70481ee8493096c12482888e1b05a40f68d1b084234122a1c5430e851c0659587008dfb18a43af45f78e1a1bf42fb45bd917e1e7c2de443388662dda0facd0503e91dbe00c8017003618523b6ced30a711dae77585008ed32de4209857305111d9e16e8407089e1bd20d0ceb11bd63a740d047658832175a27eceb1087613f231bc2b50c6d087626e81790aba117a0cec19d00061c620d2c21d0349177e0ff8f090ad6177a2dec9f710be16dc12b85bd0c0a09a2273c6491d7912d611b84e6857f0afc25a466b93f219aa0b5c1b302d50b6e2a6836b05b51d6e5b580c70eb51d8e3cf85db0fb90ac615880f28b4f169c392476182d207e23afcebd0e8f3b4c38842638a9a024413145df8bbe3c743a38f9482bf3dc47c08f970806057c10e81a50e5a091c7c882de8ebb3a7417840fd86d603f41db40639412018a3adc0a502511c865ba8b2b1156133238ec74b0e4118ce7878f2085e3102421d873485bb375c16e86f50c660bc2385c2291f0a0b7c7ca85810e3914be38484a88347004400981a2843714bc10d41a98352086a298c52f0a610b560d48530843b0b5410e45398e1614e23a5c70b1df51c463858ef883a7074c388419f833e1c420f7ce2303dd1c3e6de870e8aff15fc5968b748cc7198c5b7471f8e962dba34bc69716e91c0e3818b78808b01145bc42e785ce2de21ccc01d07310fc600f801b07e1108638f8b6e87a710841e9407f818e01fa154c2a916e910561b48414889701242254759807604c4106804b094916665b581330b322e0a380c71b02dd10163808f8e82df)) (q (ReplayFast.packedGroup 6 0xd44001819a8a4f15cc1b586308a33012c09544f5985a2392252c4dd0d4d00a6106804b026200ec01484a489d313a427a8b828a2724a41344175841205d40f1427f96e20da417c851304fe0d2a289c2f90755143e2b0850f0905142e5ba84110c5913c65bc854708261e3a260c6fb0981136618e84cf864e3c72260c52d08fd12d617c822c89671cf42e144a381421d52199c413056305241d382b081af063c0c687f881a3034406b838e859b15fc2b982cd066512664fa8670867b2ddc19e865280132ad400442ed89ba0bb21bac25106ea0522004c9ff0011125e5b684ef0c8911f61498b7888eb0ad4307446582ea08240ee445b895612c45b682d100ae06c40d3445784ae09a21cdc0010735074e0e98db1033e06dc6c58bc91b65011e0238b6a88832dac136825713fe16fa21fc0cd0931023e0478b708287050c3d0440b8f062db21f6c79516d90b961728b76821f282c08743df89de1e1a1eec6dd16ed0ede2b78b788763150c5bc42ef85de2daa1b9c74316dd0c06216840a857f0f9c15f415f82be0c020c5c42d046a062a12ac25516dd021e1b98086875f02343d6412185a204820b2c41d02c90e6634f8b6e80a70cf4029419b83363c521c2c01b002e087a040c07b010211f21c0c059058609a214bc45b052e077a1bcc2c306f609a2195cb7706562f1424b43678f362de21afc77316dd0406080814e864711d45bc431b96de17143b943198aba0be428540dd9f223f2406e430389c2156a015c02b01dd045608a85e085630bec22e42af82f2157436284a2843b10440a483a705f608720cdcf1707ae066a14ec7ab15fa120a14bc3190c4d0a56027827684f711040ba843f0696010c18d427188221234157426785f2115a013c203004e069a12ac465184607c20fecbc303f9023e04783c5072507de5b787ab016e1dca0edcb7912a61ae4622864c83a316245bc4087810e12d20d1c85f156a19aa0c9c5ef0f3e16d20c8cf0f0a9e06b42b58583034a110c2018f951f0a04fc3598187864e3c820abc5610a9a120a037c3ad137901a6034825d00de019432a4133934226a45c2410f911a133a049cb790f4a2c8413340478126011c1584109875a27bc1db41038ca2087a07bcb7502920e9c3be40c59e3e0c7205cc9d3039d01a603080690ca902d6128802281632dc417d879880472dac0b3814500a204aa000c50f0a5200040bc8b71004502be4e881ce810700bc1b3406b96da05242cb80650cf9019e5b681af09de18c41f5800680470ad432b400180021372003cb6d0b2e05240c2867c8003020c5b5806703b62dbc3d585270a1e14645b681af09de01ac5b681af01062dac03381db0002149c28785190a522dbc0038b710dde0f1404683ad0d020c0a003c00716e2068c3188271028a165c011867680d712c416883ed07d602bc4e98b710c6201ac0a4808f072502be5b886cb0dc20eb446589bc81072dbc293850f13ee2db45b888bf137a0d5415c8845010600e401d80af078a0312057cb7116da06bc00085270a1e001c0a280870d820524058408396de211415c89d3035e19dc339820d0b99019e5b881f716de149c0338b6b13ee22fc22c8379137a25644e982fb0c321d7c34b8b6c80cf076c000806702a6232405a85270a1e146429481a3052e05141db8007075a02344de89d30725019e29481db021e068c0818b6d035e2dd405c81f705fa2dbc3d580010a4e143c28c858f0b222fcc45f8083070a0e041e283c3077e084c14b8007026600e407b84d909d209f433e8277069e01840c7806705a22c840ee829d08b6200428982550212167a041c2fd09be020c057895b039e024434040af89ba2db40d78b7516de051c0ab80af02ce09c40a282b9108a008c0588186815f137c0e8832303262db40d78b6f0f56055c0b38271028a130405782d108f21cec31c40af96da06bc13b81fb0d7e165c10783990322027c04680af0529061e12880f2828f09640a3829309e1043e0818b6d035e076c0fb82fd16de1eac29385190e86211c0878337117e27441d6822506be1ec41498187022a09ec2cb859b075d09ee45f822513a20cdc18482d116ea0f7c13d863511da13542fc88e4875f020c26f410f92b627440e741038002076c5b68051016a149c28c8529075e2324081800103b62db402880b50a4e146419b83ad076e0a5a081c1a3052e05141db8007075a040c087808d076226f21ddc8cb09350ec64e9865a875f00045b680510a520ebc5b6805107620a4c0ab814503450ec64e881ce875f00040ed80b50a4e146429481a3052e05141db8157000e0eb4081810f052602341f4865a873308242cb825106eb023432d41db93de254c22c40b996da2dbc293850f0b1e16445f98399075e2dc41ba8b6b0762232c25d89bd13a60d5415c884507762dbc42f87ab035e084c0ed803b017209f21ddc393010e02343c243b189ee06bc24d84dc86eb0fec1ba43af8732254c22c439993de0e621cec4630f110e661d689f716d62dc41bac0010a4e146429487b10346001c2318270860f06bc2fb42f589ba0e5a05ac09f014a02d2158c60916d50a5e29481a3078a02d2099c0c900722e0c09982b0834702940d141f78a1e149c5b68297098212ec5b881af000214a41a5859b078a001c17a8adf03ee02441c742f591962dc4048814d071d07de4658b7113a6) (q (ReplayFast.packedGroup 6 0x142e5ba84ef0a1516f646589d31375148e3438dd70f690cae5bb84f70655102615a817909ba0e6e0d7852285d30dac20c839b05d1051e5b884dd08ca16f2076cea70811033e07d80ed019e0a4c0a382fd039e274c32046a38312196e1b686e88a732dac4f9885f0d8501d646589bc80db01d4036448989de12220dec1bd16d914163b685050a7107a65b683eb041a0b440f4867c8a331d1c32d85058a0a3ae2151c7ff05461dea098cb6b026214620f8c6fb05a207c20f6c1ed0e1e367c0fc44ff89fe2db2306c31d0715120e1a086ed0b261146148869e879b185c39b438b84520e2a179c3cd05e6120a1e7c61707ed0f262cb84510b2e0f241e786bc80fb15344658731046208cc306824f00de01f2306c8cb0bc201f6048807c89e72db4109867c88b718345b743d586d615cc39884f28197032c37b83d4889311243bc440d88b61a8c25843cb908a172c1cc83cb081912fe25f89a71346053a35cc46b01fe095235ac575045e13ca306c5c50cb906160c28b6c88f711ec26fc213030b080c13b8185009609f223dcb6d0f5e137c0a2847b0c191abe4f7895513711a7e6f583f68d1b0eb422c46859be6096a0b4c1690e1e367c3b044a38e5e128a1e8c51707a1199e19885530a361a1c34f41958d22065232dced50e21192676a874a8a733b5429c45338c9214ca314c6491d7d1846314853283df382c0f745939c161c920e9c1d31bc5002e0e9800a833f067c6f14553833e3792198c19f001501ce0398de083db07b4198451183da14420b4c16906610ee62c983b889d7196c5bb44b38f6e154a24ac4eb16d90b861708b6c86df254c1b744698eca2dda14ec29d16f1094e1b5825285772c3424a426585760992066c0cd0965046e02c82d1023611a22a2c66716d90a261448b788983107c2604015801e00521efc3df16ed06a670a81ed0a22067c2a2868503521ce434686108d4f130c3c0410f9186254408746119b3e2db45b58d1b026e1c1229fce151b3e074c6f5853f0e1a06a42a286108b3f367c0e9817b0d0a38540d487390b3e1a321e8c51b07a11a7e39c81a887a30f440d446118c221ce2348c1690a211a366f28de105491a1e6f5844f0c4d10fe3cf80e90e761bfc21f46858016379428d46119bca37dc308468383a6375c0058de30a3514fe6f5800b0a42146c2278dd71bc50aa627282a8897b2ddc29f84bc8cff27442f040f58b1a03d217ac2c3170a2abc48f408585ea0e72009c0910a9a08c4346400d802600343988084872f024434641ab82da06ac1cb87a903b90f061e08b7089eb1194128449384ae13d424943c187821a5225ec4e9097a127a33dc3190c720512306c051034d075e2fd81d688ab238c47082fd0d090a5e14b809b813611522e7c22f0c19050e12b81430b9d19564e789bc83fb2db427d818d0caa0b2402b81fc8cef367c0e9800b02f6379428d8d0503da1ccc6f082a50e72086c29b85391da63af474e86288ce72dc41b587968cdf3c040bf44cf9dda2dc428184ce8cd710ec7588e9d0c523af476985391e023a9475c87350e3916de3cf885f0b6d128e30b8b6c851b0a341e284a282d72dd4212816a8a7b2db435e81af0cf913ce2a682890002108c29e43858e6a1c4c28284f2800b0e1436a80048cab2db402b84fb0ca9174e5bb81af0ba519a65bc85490ed10b8602b82e08ccf06bc010801d003213bc003465d8d5e2dba32dc2070bad18ee35a863a840b0dac10244ff83fa069a240cab510d212021dbc549076d0dbe1b784ff0b250ee61dc84df015615fc3fc43d18f6a1ce2144c3d117e60a22275c1af0d0d139627284eb170514d64fb866686af27441ab451d875a27dc20744ff87822dc20f3c4ff03cd060e0c18b6c885b1474372413382663c5203ec07d00f21a1220dc42d083514ce29985350a0a3af22cac5730dcd161e706878d1bed0bde17b8d1b02d21a0c2ca873285ef0bdc68281ed0d06165439942f793ee19c200dcb7105ee006a0fcc1ed03f1039e073812a869b1bec2584143924e24940a1834d0b0d195e4f786708927095c24986248cab2db40c6867e8ca71c04261401b8042006c3cb8b708c9b369c39b46459c2a1ce22cac22f1c2a1c1a237c7c10fb611ba25acb71096a165228ec57f0432147438145c1804e17041014333803e008400d8547066518d668d830d1a0918b60b182c282d705ac0a246279bee3832307ceb108761d0208fcb7906d6047a1fac3f5077e164a2edc21906d61c0a294c8510cd112163d98482845708ac5b542058ae612120c1c18304120812289c6050a25131e2dc84c682032dac332885f020104360a785db0cba2012080c52913e60434080460996da015c5b6818909f6069a2fbc9ef066d0c1617b830483233f2c0c845e1937a31044dd413382663c5a269c4d316f1172639d873d05260892129c54704a50a565b6820d05290b1645f82c48b871acc18e82450e1516f62a385cc83ef25644ad8b6f0b8a07da1bbc37716e9167e38687328277245409d891c8adf2db40dd805108150c0e1b089bc84cb0f9c1814171803e0dd200ac171002a1cc42a4826483af1b8c473838703ad0ef61b5827d0779094e2b98252820f2dac4fb81068ab7062415445598aba2dc2259c0cb06c212ca2a1c05116d914b62de885f02a108165b68203173a0812294cb6b0cca27cc42f847086a3) (ReplayFast.packedGroup 6 0x9ec06c4035808a1eac5ba8b2116ee00040d784dd16d63f247bd8f01083e1074262850f044e3e7c0b380350162081c27a80a50d26183c794817f0255047618c8b7081ab2dd45bb804500023f247bd8f0109ee183c7cf817f04860e2c794831c808b2de4022836b16e101160228b7716f20354211857303d501165bc8621008a0474136804501aa2de45bb8b71023a2dac2c885470b1e108c2b984ef0602092417484150f5e0be426484bb09e611b422f42e996ee2de4022811d16d6211406a8b710ae60ba42c7859109de01fc3b8847b05a20d32136cb7716f203542b98b7105d22dac2938423047e0ebc20480f6848f13f410ac1050de9075668287a6823f09b422941058f4e0f3a06acb79020a2ddc06a8b70823b1e7c08e4105808a041442f879f108a12c2082cb7916e20dac2a383c116ee106408284d309ba0c9c776843b1c2a3a742278deb1a361a44198852105aa2dac09b81af0c2e3c046cf8da70e6e161c308831f0a763e7c23482471d620c843a38f0d1e423ca43598245023e183c75286450482341415a8179047e0ebc2cb81e3007203ac39880790021065e2d3812d9d4a183a082c79f008a04740228b7916ee14fc6cf8f290c2e3a747bd8b751f9638547808b6b1a3604dc3488da70e6e154c34387390c222dc47768327063e14ec21d810516d60fec02b8b7709ee2de45b8836b008a06bc3cf88450a8e0f0410a8338820b3ac437887471e1a3c8435982451f3e0e2c18e817f0c1e3a942d386a11a0a025c082411d90be172a082c79f06e61d4c45f85f513a2238449482d905fa04b43a68bf3108a1374057811d032e04140ea8a330ec50ce65b582770da6103a17bcd1b1b3e1d8215fc059050504c649589290eb21282061cb6b0592030a022cb7116f22ddc1b5804501a20b144e9807d835e1dbc0a3404596f22ddc022857305d206bc5b5852709de1b7c31c807d013e1a5a06dc4e1057d01165bc8b7106d6151c1e08b77008a0b144e986190d2d03463cf885f0581030e5b8836b16d606bc26e86bb0a8e0f0427a802305f219cc3b7820d0262036c068404596f22dc41b583271dda030c2278f291b16346c0b481b716ee06bc70a8f010832134c02282f70b0e199c299831f1d3a14ec75282b71e1a3c8435982451f3e11a4307811e841737ac22240c396ee2de40618b7106d62fcc7948d1b0c2e362c780833904162dc41938eed1d6210ec0db81690aa60ce415283310a36385439c821b0a6e0c7c29d8f7b16ea3f2c74e86f10e8e3c3479086b3048a3a94307817f063a3e7c1c5420b9c2a0edc2d340c389ba2dac0d78b7106d6151c1e084f50b1e164402b805307f60c443ad814502da07742d4820f0416165c1f28b83013e030a071cb6b00ae13740d7866305a21b5c20780e3014a05b4231433982d21cbc3b08d9e82832abc21840d396e20c9c7808eed1d3a144419881ed0aa6146c16a86870e72184418f853b035a37ac68d8f7b16ea07e439785a71d4a0adc7868f210d6605041c5814b063a1d9c06942958f56211c18482d116ee2dd42778411092213740d78317067e0a541aa8b6b07f608945b8821907ba1bbc1a3833886370c747cf874e832f0c6c2e288c9032d161606a85a68acb14ac1bc455b8c361b54337454b93d6271c4de40fd9e02152c29d8f0d064e3bac15b40c38186159407e41419a362dac6f58f010d660e2c09f831d1f0a05fc2c0875d0a1a1d9c0a08f9486f709841bd424f875a1474028824e828305042f844e79e023bd42c285de876b3ac427386c0814302841e283b4886309a448d83ad0e89105e5ba84170ab5104e3e3880083c32dd4209843081a71d740bf40d1871a034406981e08d8310ec3a344af96ea104430c84ae83bf2de459081de8d7f3a7475246a583ee1162337c6a5043d19163978e150b4d09e65b88eed064e1bca13ac27504f213fa15dc9cf0575047e7e58b710cde0c7408f83fe8b0f154c2c386448d571bd427e46a18e5e09046cf469d856e179a2ddc5bb05760bfa1c7c38f0585064e557819281ff03fc41e4649917e0732315c72f0482367a238c62b08e1183614989ba812f025c3cf8847096117e602c818f09290e161c28ef48bc7369c1e64151965605422c4c43309ee247a28cc05904220d3a266c7ab16f112fe30b872e80c70a4c57e806285971eac16544b7889e096a04bc79f012d1176056845c893b1cd4324438f960e12fa190ce9d0de10ade75282b685cf1cbc1a042b78c52146214ec7f30fda1332123cb770832127204bcb71012e274436c4097917e025c4f2805905a226f435580de81cf256c5ba8b210526096425b40df81be039a0d8c8eb11ea26f2095c6b30c19025e04b8b710ab9025e5b880970b360e4c048409796ee04ac04b85f50bf206c20efcb7914120a720d8c4d509b904be3968f9f048d04ae0d8837281c32de414e847712b6162206ac22f05cd025e5bb8847012e2dc406a859b05c50356423809706e606c4168805904ee22fc4e881b116e2137417183c3077e15740bc838f05fa237c3a981df055a0adc274409793a20b4402c80970d3a035407086a1025502765b5809d025e0c821dbc3b716f106d60a281b50c710a4614886ec8907375c241456d899e0c722b1c21909e113ae2b6856317050dde20f841106ed004604885e2801f2ddc008800f036613aa35dc4dd08c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc0fc8d9e81070c5c2bf862f0d460662031c4211a0a1cbc0fc8d9e80ab3e7c5b883271e02385430b8d8b1a3605a402282f70e5e169c0db85530d0e1ce474e8eed056e3c3479086670c223a94314850501fa2dac09b8b7700023f2401a844f1bd63ca42e1817f0c1e0bc414a86f51a0a101c6cf403f8002077a01acb77035e003c25280450f5600d442f8b77000206bc35d8b711642003c1aa80d10ede00fc10c86cf0646298c209403f96e209f416285590d3500d65b883271e023bb470a844f1bd6362c0db83310a423a7416a8d1b02d2154c34387390c220c7c29d8b77008a00040ef8f6b1f92185c17b872f0b4e3a9415b8f0d1e4207fc01a8b7116ee011400081df16d613740d786bb001e104418b83fb0ab21024301828504fa119c04f83b2806b183c0bf8243027e3ca418d400f808a003c01a884506a900d65bb80450f562dd4007803516420d54042826101a221240228b7116ee06bc3d584dd08ca1dbc24f832d04fa107c20c88cb0d9e1b342e6834b13a60bf421b89bd0a96075c0ec89f905e604f401f400f9c2a113c6f58d1b0d220cc42908e9d05aa2dac09b80351ef62dd402287ab001e10fc6cf8da7079a154c5b880b702c60a4c0318f6b00aa0dac7948fc906460b4c0698af31f3e098445f82210856036407283711a0a1a840d04055808a2dd4007843f006a2dac5b887ab016e018c7b58b210526157c70a844f1bd6346c34883310a423a7416a8d9f1b4e0f342a986870e721844776831f1e020c9c29d81371ef60f0402a80450f562dc45ba8b21001e10fc01a8b6b016e0a4c2af83c100c63dac0b18e15089e37ac68d86910662148474e82d51b3e369c1e685530d0e1ce43088eed063e3c04193853b108a04dc7bd82610b961a243468f9f10c23ca40d6809316ee01143d581af08320f045b58b7109ee0c441bf85d303ce015c20682e109b616f40fd8125042618642e681670106085c02f81350979024e758843b117e10a421586f1044a186407287471a0a087c2b58f0d0d423c842d386b31d4a04fc3078f85012501567e482d31f3e18fc0698eb1087622fc21486f10c321d1c02a821f044a3c3468284e70d42065a069c0450f56003c01a8b75087e02dc1498b77035e089c20f85d6812705fc0f9400f9c2a113c6f58d1b0d220cc42908e9d05aa00d40228b7516423dec3d58f011b16185c0b485530d0e1ce43088b711dda0c9c18f853b05ee1cbc2d382b71e1a3c84007836b0432176c7948f6b0d6607fc09f8092801f2dc41938f011dda385468d86911b1605a42a986870e723a7430b803516d60bdc39785a7056e3c347908ea5089e37ac198852105aa184418f853b16ee06bc26e8f7b16ea003c5b883271e023bb470a8d1b0d22362c0b485530d0e1ce474e8617006a2dac17b872f0b4e0adc7868f211d4a113c6f583310a420b54308831f0a762ddc26e81af026e3dec2a383c11e521acc1228d9f1f3e11a4307817f063a08a47c2858102be08e428084fd0ece341431b869701d61862007cfc903be3dac0ff811d1e521acc09f8f9f06920ffc7c68f8f063a12b40bf84f50c1e003c1ce805707f61d6a049cfc90f560c8c7cf8af915e60d2445f875106f626e201acb77008a1eac5ba8b21006a0214000835501a6107c3ea809281a701143d58b7516ee00045b883271e023bb470a844f1bd600d42108d050a220cc42908e9d05aa0d5442f8383183a05ec2a986870e72184418f853b0c2e077c7cf8d8b109209847b58fc91ef60f744658f290a9606b46cf81f90e5e169c15b8f0d1e421acc09f8f850b0214347ca81a301c9021621984f70a5900d601a853f1c2a346c3488d9f1b4e0f342a986870e723a74308804516ea10fc5bb800103be3dac3d58f01016e2dc47768293064e0c7c169853b1e5206b406c8d050f4e12fc2d38ea5056e3c340428f2101a9021602287ab16ea2c845bb800116e2034c7948035016e10fc14982d30ace0da42e5886116d61a2434681af04c20554113841f03be157c7cf81630a7e385468d86911b3e369c1e685530d0e1ce474e8611026e3dac7e48f7b0c2e0f7405788cb1a0a183431581390b4e03943358057010a0bec19c40d9917e0d5a069cb6b008a00d43d580b716ea2ddc000843f052614fc70a8d1b0d22367c6d383cd0aa61a1c39c8e9d0c222c84776831f1e022dc4193853b03be157c09b8f6b0782034c27b8eb1087622fc21486f10c321d1c10f82251e1a3414790862b03fe169c75280d481a701143d58035016e2dd45bb8001087e0a4c16986890d1a06bc0aa8227083e2c845b881df0abe0f045b583eb06720f7413f80250b7a05142d485cd02fa19f201ace151b16185c5ba8b77008a00040ef8f6b1f9200d410c8f29015e3e7c68280d31b3d00d674e8e150c2e346c6c58169008a0bdc39785a71d4a2dd45bb800116e20c9c7808eed0d22154c3438739056e3c3479086670c220c7c29d81df1ed607fc7e4811d006a03644238d051e523e7c0698d9e81b301143d580d905a212c206cc04516ea2ddc0008e9d1c2a185c68d8d8b02d20bdc39785a71d4a2dc41938f011dda1a442a986870e720adc7868f210cce184418f853b03be3dac0ff80d509ba06bc5b58fc91ef6367c1f58f9f07ba3ca446586b301a604fc1c58d051f0a0c744e8858102fe01bc286860f1f2a015c0718f8d01be) (ReplayFast.packedGroup 6 0x3bc0e481c30dc2062c040814480e3003c0ed807700e22dac3c08b77001e1e7c5b5885f0cca27cc35c8653010501f642f85ca80e3003c0ed807700e2043c45f86af16ee192404481af16e2106417284dd0bae164415a81790eee0774156820f06d601f41d885a480e32ddc0078b750a8a19245ba8b71117e27bc038408396ea18ec4c880d680ef1e7c00789ef117e1abc041800f0cae341428886171b3e369c39b85530d0e3bb45b88649117e1abc21d8eb10f3e076c15d8f2900ee2ddc0878b2b1c2a14fc39c8537063e02246c581f90e5e169c1da86bf0c1e3bd478781870a9e1acc2aa80631a36152c332885f0346064c296407780ee2dda041cb6b05de1e042a589510106045438f408396d6217c332879f057605bc4018b29131e26144048101088217bc44984b880c72dc468285110c2e367c6d387370aa61a1c39c8eed1b1607e439785a7076a37ac35f860f1dea3c3c0c386b31f3e06bc09b8fcb0106133c18e838b1ef61aec2048547043a0dac031876881131e7c05b85c506bd020e682876709f901de0078b750a8a19245b888bf13de01c6204821d137208643348063847e0eba02ac9ef117e115a027c20104ee063c1688642808b003c4f98670807f37ac2278684801f2ddc0318411001e2ddc01f842500c606342be84ef0b5601145b58b71009e06e40dd877102ce196c044404f96d60254038807704a20a340a44045808a013c4228354809f01145bb803f001e018c3d5804f001e2dac1648b77035e00fc031818d09de10445b8857d07de022c2e0404f93ee13bc20884910afa06bc0c68b710126159c2578619057216bc2e0403f96ee018c01f81af094900fe022804f007e2dda027c04f008a01544fb86a480ab2dc402287ab009e211400785af00aa048c5b580a902c6018c2be8b770b9606bc0fb86a505060c8c4fa805915e62164316808280ab003c5b580a9009e018c0228b770002021c12986a5046a093a027cb7116ee06bc007806309de01143d580550146167436f88cb0142013c061826f13ee14d406540c381862dc40d784ef009e002404989f70b5219541c0834e80ab2ddc5b8800f00aa2daa065ca1714b6298406582588143232c10c85dc809f06bc35d80c3082206342be831709da02841d386150b2e013c33c40c3882215f4187848f091102f645089230381018e0318045017a21141aa40bd817a2dd45bb80630146077a05ece151d3a362c0db8331008a1eac031817b0aa6146c16a859d0c2e3dec5ba800f16ee3c047b58b711dda0c9c0518fc9001210ec4fb88bf0126159c05e8eb10a6e0c7c29d8f29061a19542a581ad1a0a3e7c0728d9f0ad607e4286872f1f2a0a947c28739027e02142f240bd8c322dc40d786bb09ee17741f685cd029215442ab830b06de0fd41fc83590d7a0d3a051cb7109ba06bc1b585470782024c03e85a9172e1352049c9d30589018e5b88093008a2dd403187ab016e10fc1494093801e011404980630f562dd419180b705a6172c3f8846e81272ddc022800f0002106416d406396e2018a041c8bf02820de2031cb7500c6003c5bb803503bd018e5b88b77001e2dac02ac1af0c72059404883190cf6196c0b380a2806b2dac1e980870185003e0228035108a0d540318b77001e01542524063835e2dda02ac03516ee01140008b71001e1eac05b805515fa00fc070857f00c6011401a8b77000201543d580b715fa03847cf8b1d162a00fc7948b71064e3c04776853f1c2a346c3488d9f1b4e0f342a986870e723a74308831f0a763f245b58137010a3c3479085c302fe183c75285a7117e058c0fb842b044a0dc468286a080c72dac02b83fb09de1044248837d04a20c440498b6b09de1044248837d04a20c5c1fd80570332121c3ad8189087a118c24d40559e522dc41938f011dda14fc70a8d1b0d22367c6d383cd0aa61a1c39c8e9d0c220c7c29d8b77008a00047e48b6b001e13bc7b5841105be06b40318f7d092215ac7cf850d1f2a3e1409f86b31e423c3404283fb0622015c041831116d60fec20884ef06fa123c1f88579082e02f425d84d702ce0152041c251012600d45b58b71108a2ddc00784ef008a1eac188808302ce06241e5408396d6015c1fd808281271d6c3b840859d3a3ac421d86fc81070494168830880c73ca45b883271e023bb401a853f1c2a346c3488d9f1b4e0f342a986870e723a74308831f0a763dac0d680450f5602dc5bb80011f922dac0078b21087e0a4c7cf847705a6172c0d7868d0d12036468287a7097e169c75282b71e1a3c84359813f0c3e3dbc18e817f0c1e0c4402b860902ce0484237405589de1044248812716d60c5c02b8273066a16641b1835d029100d601a8b77035e003c25240359c2a362c0db804500aa05ec33385530d0e1ce474e8611084234145bb80011f9200d430b800f1bd63c040688b711dda0c9c18f853b1f3e3ca404280630b4e3a9415b8f0d1e42170c0bf82f10126183c5bb804500aa003c01a87ab10be2dc4068805307f60c5c0d784110d761dbc13e80830bb61bbc1dc818f0a15024e68c81af0c2e362c70a86bb0ede367c3b3814b043902167948f9f1c2a362c0db804500aa05ec33385530d0e1ce4308831f1e020c9c29d84211a0a2ddc0008fc9006a3df430b800f1ed60b7c0d6856b0a1a3e547c2813f0d663c8478682b70b4e)) (q (ReplayFast.packedGroup 6 0x17fc776802516e2043c45f8031001e00d45bb8b79007e167c70a8d8b036e05ec2a986171b3e151c4f7862308e6011468281f90e5e0a9439c80fb063e16442f085dd12a23ca40438481035e1aec7cf88ab1ed6152c4e78063001e00945b8810f117e2ddc2f089cf0062152c776859f1c2a362c0db817b0aa6185c6cf80451a0a07e439782a50e7203ec18f8f2909023e7c7b589271d3a021402a810f16f2003c0128b71117e17844e989ef0c4617740d784ef066606340a389930b52009c01440559ef6015442d883f069a171a031c2690d92162402c860b155e0d3c325820d0b3a3a7404282f500aa05847bd86bd09e20afc15883db04ea09ac04680b280ab2de409980e50a8206b42b580cb034a030c2018f950df21acc3198ef50b0a04b201fc031001e00d445f85b70f3e217c0a885dd0ca6182c02a4035917e003c4f7803512a626e201ac10f16e222fc5bb8b79006a2de47948031001e2cac3cf810f1b1606dc68d81690aa61a1c5bb802516d604dc0d786bb1f3e22ac4f78eb10c2e3bb47b5803f1e52018c33f800e80c700947b5800f0f3e2dac0878b77035e1aec0188b2b09de020c7768d8b036e346c0b48b791c2a199c2a986870e7203ec18f861705ee1cbc2d383b50a8206b4031403f9ef60204007867f1dda043c6c581b71a3605a42a9868701b62dac09b8d0500e600fc10d80fb063e3ca40188b71004a3dac49589290eb20c9470a811481033b1c1348589012e367c0418d05011201cc08084b71c2a0ed433b8541035a018a018cb75006210445bb4031801e00c44f98b750102254c5bb84ef035e137421a40818062043c0408b77035e03443b74081821e2dd45bc800f006227cc5bb84ef035e137424d8435119608642f089d3028d00c65ba803108222dda026c01d02e100c60188b7516ee003c4a989ef09de06bc26e843480632dac5ba810f16e200945bc8547010213ec5bb81af09ba021c029809d002e1d6401d820d03560d8c1b286c7049a13ac08383290512059c1ce8591006212340268486813b2dc45ba8b6b16f2020427d8b7503c215cc0ae83fb062e0ef404f83a681032de45ba810f16ee06bc01284dd16e213bc00789ef1d620ccc6c58d1b02d22dac09b82df1efa185c7768f6b087622fc7cf849b1e52195c6828e1500e606a408687390a6e0c7c08a818d0aea009c04080f7137202742b141158b4e1afc1da860f1dea064206bc0ab01ad043e00789ef001e1e7c422845912aa25442e284aa813b2dac16482350b42059c028809c821b1a442a982a50d41041e19d8312820338542d340778c2e01da07ec57b01c60b7c7bd40e19ede038207dceb1087614da075c5071f25038e09f857081c304fc7c340df8662148206dc3310a35002e005851a81b3145c28d40d59f92160a069cfc90885032e7e5858281873f2c22140b7881a2dba027c34f009d028e0d784a4814310641bb401180222dc204ac0fb096502260398222810f163c06d407383da01ca041c351033620240f4407b88ba1a5203bc1950e6d01c618f85408053080c168846b00b20d3a013c1af059200a2012cb77001e01dc5b580710f0225444aa807b05a20954012802709ee06bc041800f00e201dc5b584a716f21e0410c86b516e1020e0418519022a021a03dc00f00ee2dac03d8071004a06bc27b80270f02255404185190bf2021e5b589f30f3e2cac29c866510be1c5435c84c70219020e5b589f305dd01ee0d7800f00ee2dac4f98071050601641774027801e01c403b8b6b094e2de40128b75031a18ea012cb7700ee2dac45f854b001e1e044aa895113e601c415d808311561204012843309de134432585b90b3a0bd42dd84ca804b003c03b8b6b0f0225444aa8071010622fc2a5802505a209540438071004a2ef403b8083035e003c5b58781004e0b445b58481115622fc4f982bb00b2046c09d8793023e08ac2f4807b14ca261c08c8564804f0804106800f00ee2dac3c08071094e2de401282d104322dc40d78083004e024c2a385cc810f022408a808680f722fc5b589f30a26120445582bb0f26047c115810714ce14bc143402782b608241a78059020e0152012c00f00ee2dac3c0895112aa01c404188bf0a9602540078b6b0f0206bc5b88219094e2de40c684230506009c1ef84f1004a08dc03d40958112021c0c7805909fd02265b58481115622fc4f982bb010e182c32585b90b3a145458b82f4810f2dac4f982ee8107003c5b58b710f0208642538b790d6a2dd203bcb7716e206bc03882c9001e01dc1658b79010e020c3de818309ee014c23082e108c60e741d1824d060a0524128808d0cae22fc24d81c9038e03bc2c685e080f722fc2f0862113a60f4c1ef8547028a01ec03c877500860e9a041c2bb00e201dc00789ef117e020c357810f0f3e22ac16484590bc209844e38089001e22fc2f089d300e201dc1658b790c42021c2a184b48113022421985d1053a1c8408a825481132cac27f818f0e42145455a8aaf188617bc5c289890a55020e0078b2b0f3e22ac0d782c9092e102c10880590e2a09a4155892912460f6455a8a4d14ce043442c838e80ef01c45ba81fd117e003c4f78657035e102c02c82c9092e0844277818d0a8a15bc0ed879f010e15d421182810b5602542d882b304a20564046891d07b2095c098870909521fb42f082c113a6) (q (ReplayFast.packedGroup 6 0xfe0078b77012200fc2ae84f716d60086010801d00320ad40b981af04ba01aa01fc85f0f6600ec5bb807d060d00ee15c84b0806f067c3da86270206193201ac03b007209f4098402d87860efc0274025818a04cc3b5400b9bae096c0398054800f03445b682b516ee06bc0128b71000e2dac4fb80910126159c01f400781a22db45bb81af16422dd42778b710122009415a817b1b16385408c8b23185215fc0038b7116422dd42bf8b231efa046470a8d9f16da003c068817b0c2e3bb45bb84ef035e031c06486b7008a0864318816b1bd60c9c7948dd703a61ed439c83d1056a362c7808e9d087600d4308811f07ee1e2c07686f50e321012003c007009603e41068759005a274433a892b070e22fc34788e0800f2ddc5b883271dda2db40078dd71b3e074c3da873900163c0402980fb0f163ac45b88b7516ee151413e8eed16da003c6eb8d9f03a61ed439c8f7d000e19440458deb006d001e5ba8b7716da06bc2778eed16e2003c6eb8d9f03a61ed439c86171efa10ec0ae80071d3a18c401a86f10cb6047c096405396ea151413e831707f6014c02e813502c100b60168758808b2ddc26e83271e52375c0e987b50e720f446c58f01086a30ec4fb8d1b0ec2047c29981410f1603743598245008a04cc74e822505ba00a201fcb71088e05e42d140259c2a2c845b68d9f01a205ec08c8b230afe003c6eb81d307a21ed439c8e9d0c223dac30b8d8b1e5200d408f800f02f22dd416f8617056a375c7808f7d16e23bb41938091055e0adc3c58deb01ba06b41fb86b3004a1be420884dd073600fc1be87190c261bd4014813281a32c8c5b883271dda38545908b6d001e375c6cf81d301a21ed439c8c2900fa2dac09b83d11a363ca408c8f01087622fc0b18d050f4e0304299878b01da057c2e540ed9efa043c0948e9d01d9058e5b785c90cb905860ae865a82bf003c6eb87f30fc637ac700821481a3034408d415d96da2dd42778427031206e4345414783da17643918dd7028e07e206fc0df01b6113c6eb819e82b7137431b41518aba1e8a0a3c00f1b3904b674e80531d623ca409641419d3a0ada08cc8bf02322b6456d8b21164630a42bf8b7716ea108c11285dd027e1bac5b58b710192021c1ea85ad01221ebc3dd83c3077e044e089827c82332c845b88adb16460ad45ba811915b6089208cc1410a4e0d4c0a383e9075a04642ca414782320dd20a0c5dd16d504662a28b7682270ad45ba817300da097403282990551043618c81b4801b152400640eb82260464075810c801f003c5b74121822a048408c412f8d6604cc097413f96de003c5b6413d917e271c226412f8e9204f2086c10d025d04f608a8613021a3e44097c12f034900965ba8f7d05be009209dc761023d04e626e8179052e180a09ac09f085a1bba099cf01064e1c9a01bcf291d623a7421d80370de217640f2812882631ebc0a2412d8c3a04a61938f01093a037435982450e5204a2095c43b0e5104a6784866d008b1d242bd80d5034a034c08a8119008a184a075cf91008a03aa002c6ed000a047a092c6b302471be408a4045808a3daa005c1d30015047e17382910d3e164a08ec0890239041e758872b023d00a60768384804b1be40718107004a00a2090c2df1ef6184a08fc43b093903a621d80e8823b3bb43944063837a018c5b7401f859e15e400f411b96da1a442f141199f2e1dfa08acf950efd00967ca802482273dc47c0410f9d4e18a2065cf9f019503567cf80d4821b3e7c28441079f3a0352074c7351ded013e0278b76804f009c5b540c1820e030203ec07d16dd02560748094820f01dc251410180ee367c12084a302022db207dc21b01f5040630b8340814f029c1ad407780ee2db207bc4df16d9037678083270bcd03463238d1a8183185c24140b39e0209e2051c19d0d5502765bc809d08fd023604680e081432bd45518528813b311423b40978d5a1aa42da408d8a061362044c3270c65020e40c823c81032dd453f871680e71944039407b87520d6a03ac0a316ed01ce303855a80c71ecc38f405584b611440f7403f9f2a00fa027c39f09ca127a026c4230409011616f86b0808703042d2403f81c6037201bc1690c6a07b201ac1f90c6a1d82018c2fb0c8100a606981a4804f29ec53c81c50cb211c2012cf9d0805007e1fe84f8802f0b4423c400f801e005c5bb80a10832133200bc10f001e009c0188b77035e137427b833f006a188c00f85e1002e274c0a3401f96ee043c0d7802716e2009435d801f0a8e188c01481490f7900d62ff8b788063007c0918026803f00c4007879f006a27cc42f86650e0200dc087803510be003c013866508922ddc0d78031165613dc027820d004a1e7c0b7818f092a1aec26e89f316e2014c089842105ca01d425389d316f2007c1ba40378d721a9a01ac00f004e00d45bb81af09ba13dc19f81cc806b009c5bb81af09ba13dc19f8037002e043c5b58b7916e2003c33f80870a8e17844e9804d018e0dac01a403796ee009c012810f16f213745b58053003e0b9419d81af0d76094427b8b710a8e015c018800f165605242cb81ab0eb2059c1a281290156013a00fcb710a8e007c01481ab049900d65b8808d09ba06bc5b5805700860b8c17c803707c20f6c1ce816d03ba1af420082cf081d00a65b882fb00f5009e00788bf006a) (ReplayFast.packedGroup 6 0x94418c802280c72db420c813f01220ad42a4817700da01a413380510e61011609f8474806f00dc09f8474806f1bec09f8b6d046208cc5bb841901220ad42a4803709ee018c1a6807d016e0b445b5804506220f0405a40638462149419e824c806f1bec03e813f0a920dac1e0843b1d6238540318e9d05aa14dc6cf8b6d045e37ac5bb8eed1ed6375c7948d1b0d22046c01b85d90e72021404981ad011222fc4f783990e7a1cec26189b881130374359800102661ca430e86ed08121c6203cc08916e101d635980008087367c08d8d8b008501c6032861d0255010e5b68d9f0c2e04ea000cf6b01c203f4090800080670adc0384009801e2ddc2088b710aba180c245840902a20ad40bc809104ba00cc02484dd030206bc156807900ea002410c806b05c6010c2714009801e3a746eb8d8b036e067c06d8e1505aa2dc404882b5055e37ac5bb8411060e11d420480090c4e1ce430881510296157430183e3035e13bc26e83bb01363bb479482df1ed6185c0578d05028e1bb40a08093035a177404882b5055e37ac68281470dda05e42ae825d1ed6375c68d81f5011e00a431986b301c6000408a81bf011901e600785490836003403c40a396e204345bb407982f22ddc1ef81b500f20eaa012cf0109fa03a4784802480ef1acc2aa8076812b3ac4083872b023901de7b58b751efa0b7c03b40939dda2dc41938070801337fc328823b0011023e6eb87190516082a045c013001a17f2043c1a700b6017c12f408196e2024413280bb07ce0e4a018c14d006101fe225863c80ef15ac0918000809b037409280018002013406a406f941a0cba032c0c116d901766eb805c800300040d240639b3e2db400786828003034c00080c2809f013c5bc4007800e2de2026c0010195011e2608b78807f08845bc4035812a2de2016c68916f100ae1258b78804f0bac5bc402192b22de200fc95b16f1006e5048b7880232bd45bc40098aba1982000c00116ed001642f865f0ffd00065b88b6f16da000401f8091000a2dac3d9809300ca09f403e80c4800300ac010800516d62dbc0498b6d001e0244064854d06d6004404780070f66217c4fb801f0076182c3028293058a04f44e78009000a2dbc5b68b6b10be000402687910d2d00265ba811705ae002438d814f004e20041a1801b102a098a015c00516d62dbc0498b6d001e02440648065077e0f0c00387b310be27dc00f803b00c6153400082c5117e273c0158b75084601343c88405010e044a015c85f0f66001c004814304d100860028b6b13ee116200fcb6b0cb216fc3ff401b96de1ecc0028b6b046608c403e810c8023022c1c9400596da003c008800500fe0e740098b70802300145b68001085e0cec195400596da06bc5b68b710a9a0dac008801b000200142b984ef003e22fc15a802104a200b4048802b16e215341b580110036000400284230ae6081445f82b50042094418a8231005a024403f80350222042c0e686e4805707343d780f704fa06141f3802a806b03d407982a700690046010802d000a2dc40008423040a22fc008858d054e08c40b3852707aa094415a803901e500860028b6d09de2dc400780910a9a0082008c00516e20f540008423040a08c40b3802d072900160028eed16ea2db40648b71001e0dac45f81cd1e020c9c21d8eb11c2a37ac0168d050a22037c74e82d50a6e1e2c2a6801b1ef6375c0cf8f29026e01bc1e380470022024c68d80770a46176439c808501ba1acc1228081017a0674376861d0e5204cc3a480c71b3e091c059408186322dc2037cb7106d602442a6839105f100165b888bf16da003c1b5854d000a2dc41b5854d0781001604080050b1a024c04f83c500de26f4093810902ce147c1cb40059dda2dbc5b680c916e2003c45f81cd1e020c9c21d8eb11c2a37ac0168d050a22037c74e82d50a6e1e2c6eb819f1e52024409b836b0a9a02042c68093029a346c4ad80770a461ce404280dd0d66091400283c707220bf434b80a1917e26f42fd81b111e623b406680e6800b3ca45b78b75117e07345b88eed1c2a03245b6800f1bae14440cf85230e72021406e86b31bd6176474e813d087608840678f7b0f663ac434b85cb0b8a21646cf84ab0f4e0414427800501ca18742b5872901d604cc7b58749018e02f405180b2810300b45b6800f16e2024403f82b500261cfc078404796e20be2016cb6d16e20004007807f06d615345b787b3000e06bc30088bf0bee0cdc24c89d1027a08940b183ad15be021c009867b0142011c00d8081085e0dac2b9801f0dde019c3d782c70059020604080ed0c1a17ac24981590d2d011e5b78b7100021ecc5b681af117e058c007807f002619ec0508087044a2b7c19b83ad027a126418685f70c020dac0038167028a049c0a98293008e15cc16682ff16e9011e07684ef003e151403383c9008e0b4406b867c81db2dd417f82d681a32a9407640158a92106400a81b301a103b62f982d881d72dc477680dd0e5204ba068c2b5027103262bb8419000218842e740c78af603aa062c2b5035e101204dc4dd02f2026c301409996d6346c09b807680c31af4030408b81320042039caf116f101ae4a98b78806300c45b8406596e215341b5839280c30e7c0ee405d85ce002a02acb79000e0d9a029cb79000e1212027c03f16d90116032806104b9)))) (q (q (ReplayFast.packedGroup 5 0x2dac016800f1bae346c348819f01b23a7468280990f6a14c478081371ed602ac054809f1b3e04040ea800b0c221e2c0d680010046001c00784f700ae013c487890908c60a8c0d381490c12021c02d818f00be000c01d8389004e21641a1808280033ac404280dd0d6600040998e1500e1005601b89ef08b10046002802300f900260028023001201f45b54009800a008c0038063003e00842e28b7104322a9434c800916ea157400a806f00a600e41b0801b002203342f68455007e04f449382c30da2216407f4009800a008c0038063003e008422d8b77035e0ad427780050046001c031801f0042171402a8b7104322a9434c88bf002e22fc5bb81af056a2a9434c80cd0bda00b402c8277039603c44e98008802f00f401c8157005600d40c7867d0396166c078808106961a041f282fd01a20b64312875702b2005c03385790ad214f2004c1b111c100160358023000e2ddc002806300aa08640078b71012206bc15a83070ede13740bc855d0b9a0f0413e82ad07ce0f9430a829f06960184274843907fa127c05f87b0800b003c5b880911dda01ac09b8dd71b1606dc0cf80d916ee06bc30b82b51e52001c74e8f6b00121024183847502f215741578b751c2a09746f582d5008e185438c82a107ae012431380050e72367c68d86110ec2010c0478033056e00a40d680790d660004099856d006e06fc0578d04808f2ddc04d80b1008d001642f8023000e001404b88010ace1c6c340830280d72dc45bb8b6b056a024420483070aba09f403582190d020b12035cb6b13ee1162027c00d009d014e0068052800f00340034069801a058c5bc4063801a0272023c00d008d015600681da808b003402a403f801a00fa01ac00d006900b6006802c80830034169403d801a0742015c00d005500e6006847c804f00340134021801a008201bc00d00d5007e006801e80470034147401b801a01ca00ac00d003500460068010802711dc006c00d00722dc41b58b7709ba04fc0bc841916e215245b68091056a0e6c045834b00fe0972006c13f02f2152400689d300260fcc00a89d10019005615a803d01dd004e009800d13a62ddc26e841916e20bec31e80ad0c9d004e5bb84dd02f22db40d7859703c60ad2006cb7709ba05e45b681af16e2152415a839b02ea078c00a813f16ee2db40d7815b02f20ad45b880910a920974009803d004622fc5b88549001a0dac02082fd0baa0af2011c2c516d500562cb82fb0ce500365bb813f0046003415a80150145008e0118b70804b10ec7588e9d0c3a0254012807480472dbc1b585490782011411882330df62ddc01b8c1d03e21c7c5b58b6d00c6) (ReplayFast.packedGroup 4 0x75402e800109ee013c1708149002e015c017807a802f2ddc45f8b7100120014007858b000e008c009856101720e3417c801116d602943b8802d002a3ca41128d0500623bb46cf81d50132375c68d8691033e1ed404f821f00ba0004170804f09ee000c34682e3002e0e841d280a68037147402b8e150e7200046cf87a68017385439c86111b3e1e2c0ea807700ca1a72000cf6b1e020c9c74e800f1bae346c348819f01b202643da85310c221e2c0d68b6b026e0002001c8bf16ee2dc40048005039e162c00380230026158405c838d05f211644fa89cf1dda00c409e801116d61a3401682251e52005400d88bf16ee2dc40048005001e073c2c580070046004c2b080b9071a0be4193845913ea273c7768031027a00445b5802d1bae346c348819f01b23a741128d0501321ed42988f29087600547808f6b06da1dc4001851d0096015c02887191d6208b429b8deb0f16176470a81ad0015006e1718017081e02943b88002802f22fc5bb8b7100120014007858b000e008c009856101720e3417c83271dda00c46eb80111a361a440cf80d91d3a089468280990f6a14c4022841f1e5210ec00a8f0116d63dac02c804b00ae0144066827d0e323ac402081770a6e05542d9878b1bd606b42ec8e150017096c37686f1004a367c10a4003864e)) (q (ReplayFast.packedGroup 3 0x1a416a8d050a6e02643c587b5035a1ce4003400b88122dc410c827d0d020d2c17e800d039e02845bc40078ad6021402640038822003c5b8855d01220ad40bc840909ba097413e82b10b9a020414d86ef07ca0ff41384001801e375c0088d1b0d22067c06c8e9d117e089468280990f6a14c479480151e022dac09b800916e23bb4193800b117e2dc40048005001e3bb422c801116d600b46eb8d1b0d22067c1128d0501321ed479480150036000c45f8b7716e20024002800f0b16001c01180130ac202e41c682f91dda00c40088b6b0d1a00b46eb8d1b0d22067c1128d0501321ed47948015013e029410f87711b3e) (q (ReplayFast.packedGroup 1 0x2ddc2088b7105da0044004800104322ddc00a800316d5001e7bd800b064e3ca4780800f1bae346c348819f01b23dac74e8019003a013c2f88eb11c2a) (ReplayFast.packedGroup 0 0x2dbc5b68015002200240028b77087622fc0008b711dda02442ae80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000810a000008040000400000000000020048010000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000810a000008040000400000000000020048010000420200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000810a000008040000400000000000020048010000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 76, 87, 90, 101, 154, 174, 183, 205, 207, 212, 219, 234, 250] 0x40004000810a000008040000400000000000020048010000420200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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

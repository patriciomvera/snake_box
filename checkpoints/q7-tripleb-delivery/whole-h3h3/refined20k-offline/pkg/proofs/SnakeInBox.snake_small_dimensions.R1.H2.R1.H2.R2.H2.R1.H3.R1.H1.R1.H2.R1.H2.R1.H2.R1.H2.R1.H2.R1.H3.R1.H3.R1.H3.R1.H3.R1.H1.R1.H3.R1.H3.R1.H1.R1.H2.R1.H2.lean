import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a31461845)) (.fork (leaf 0xd619431823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x79072)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcd593242)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5563234)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12689c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2744c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd159b244)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1141df)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21e434867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb956b236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212423809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd85a9248)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x104139) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e861) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4e821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcf597242)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc758730c)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x102a03) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a1) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd65a5348)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xca18c22825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a473869)) (.fork (leaf 0x14624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e434859) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb355f2bc)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcb58f240)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d21c434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5702e)) (.fork (leaf 0x1422744681d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbc5712e0)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12581a)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35469855)) (.fork (leaf 0xde1b435863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644a889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda19416825)) (.fork (leaf 0x1822844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3945a8a5)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd5da4246)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22e454889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021e43b839) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb255d2b8)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023e4748d9)) (.fork (leaf 0x111197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181df)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3946686d)) (.fork (leaf 0x1962ac45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd95ab248)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b23544a855)) (.fork (leaf 0xf61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c718c3)) (.fork (leaf 0x105177) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10315d) (leaf 0x122894)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xda19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x10d1df)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1da1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10617b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8569236)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb215c2a853)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x124898)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x1be2844f81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x18628c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4d82302)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4561234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1101d9)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1111d3)) (.fork (leaf 0xf21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x72064)) (.fork (leaf 0x13a2544681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21a432829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d42a835) (leaf 0x13583a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da394568a5)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc658523e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb5d64234)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1942a845)) (.fork (leaf 0x1822844e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a899)) (.fork (leaf 0xf61d439853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x102145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116a2b)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1ee3cc5b8b3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb9d6c236)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238440861)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c871) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x122814)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1722dc5a8b3)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1540e815)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104a07) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb7d68236)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629451883) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0x1ca19431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ba36c4e89b)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c64869)) (.fork (leaf 0x18624c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4581300)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11a804)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3446688d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1101ef)) (.fork (leaf 0x19a2444688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10f1d3)) (.fork (leaf 0xf21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12589a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee19c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ce39471863)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10117b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb6d66234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xee1cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde19c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1b432863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x1021e43a859) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63dc798e3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd259d338)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e4748b9)) (.fork (leaf 0x117197) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbbd702de)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd9dac248)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xe619c31843) (leaf 0x12681c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x20220438861) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4c821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d479873)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10815d) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da344668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121df)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1b43582d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120810)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x12363f272))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8d6a236)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc2a853)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd7da8248)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f195) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1be36c4f89b)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235c69857)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f80e)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb4d62234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x73066)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3d877) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xbdd742e6)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c1b2442b94f212fc1d744279d1a1194747441d9da614a476a42679dc6099c7724417897229fa206c75f0eba08c21fcc37713cd0f363ad8759046109760bf825d079907c60f88a7887e31e34599878487df10ec571843c87db29d43e583d087d71154574845687d31d54511878287cf21d411843e58eaa2a021eac2670abd0f363aa83cc87a7141454043d194ea244432e8682879f10dc21f80b508c208ca1e6ca250f050f2e50089e8878305941dcc3a1073a08ca1d7c1eb14f10e2651e89f9136e294a1c1ca8113de2d1c4f54377929a253c11843738d0e29d21b8c91f12462a321b7c121024608ca1b6c50106870d141a1822c867f0d0419f822c86d3216c47e43599e0a3c52160c2c11add0d5e1608d6c86ab0b046b54353858235a21a8c2c11acd09be1378c88869f09bc643434d84de32121a4c26f19050d1e1378c8085130a2463d4335851231e2199c28918ed0c361448c7486130a24639428d851a317217ec28d18b50bee1468c5885f30a3462b42f7851a315217ac00b18990bce15d8bf485e30aec5f942ef85762fc2176c2bb17dd0bae0ca8bd285670acc5e142e585662f0215bc2b717690af615b8bb285532e9415e82a9172d0b5e15e8b9285ab027c169c3db02250b4625c82e706290b3e11c860d10ca180a161cd8105d2360a160cd630002359215cc7910f261e543cb823510a2215454642b183ce29e2157c07d00e90aae5e58bcd011b18640468a7a851b314411d8c52851331bc638817f94f205fc3838a7e850f317c5638c6084df31f411f8c7e820b30f461d8c0f157e304207ec0fd184d002e0058c37184e065c00582ad057630dc0828be517ea301c00582bb032a30dc0828c39183a307c6078c1118062fcc1608be2832f2fe455e8bfa820b309c5ed8ab517b9002e161810505762fdc1568be905722f641598bc9032e0a1c144828d055609bc0058f131e222d62005c00b16cd09be1378b7485570abc5bf428d85562e32144c28d17390a1e1438bac832f0ac45dd410585760ab40ca82b3056e302c6068bf917f62fd45f28be717b62f545e18bb5020a0aa41448b95172e2e445c28197170504165d28b9f02090b0e15d82ad032a30846118c0f18220afc6038bf517ce0b065e98bcb155a2f3215fcc11181e2fe455d8bfa857b0af45c0823717050af61448b8485772fac11e8bec855b065415c8bd6832b0aec15e82ad05520a245d38ba917422e545cb8b91170a06545c142bd856e2eda15dc2b317890ae615c82b705622ee215cc2b3178d0ade5d7800317610ace5de8239177d0ac614382ad17550a1e146828717350a36155828d17150aae15782ab16f90abe15782b11e223c3c5ab42b180162d92157c26f16e50ab614382a917310a1e146828717110a36155828d16f50aae15582ad1e1e3c345aa42ad80162d8a155c26f16e10aa61438289170d0a1e146828716f10a3614682a91e1a3c2c5a942a980162d82146c26f16dd0a261438b7705120a347848f07169d0a360058b5c851309bc5b54287850e0a247858f0916a10a260058b5e850f2db4137ca7116d1002e5368b5a80130024581800a84d30024580800a84cf002457f800a84a3002457e800a849f0024579800a800f0024570800a800b001454e8006847f001454d8006847b001454c80068007001454b80068003000454a8002847700045498002847300045488002846f00045478002846b29cc5378a88846729c45368a86846329bc5398a84845b29b45388a828457297c005422994ba002a113ca37001508964e4800a841f24ec00541e58fe6000a0f1c7ef000507863f6800283bb1bc400141c98dde000a0e1c6eb000507063208006837f17f400141bd8bee001a0dcc5f5000d06d62f98006836316d400141998b5e000a0cbc5ad000506562d580028327001c2d480048323001c2d38004831f001c2d28004831b001c2d180048317001c2d080048313001c2cf8004830f000c2ce8000830b000c2cd80008307000c2cc80008303000c2cb800082eb000c2ca800082df000c2c9800082bf00242c8800a82a700242c5800a82a31604004414f8afe00220a6c5730011052e2b88008829315bc00441478ab600220a2c5590011050e2ab800882831554004413f8aa6002209ec551001104ee2668008825b0bf4002411185f60012087c2f90009043617b800482130bd4002410385e60012075c2f1000903a6177800481bf0bb400240dd85d6001206dc2bd0001033e15d800081930ae400040c7856e0002062c2ad0011030e0cc80048173065c00240b7832a001205ac193000902ce0c880048163063c00240af831a0012056c18b000902ae0c480048153061c00240a782a60002052c14f0001028e0a5800080e70524000407181720012037c0b7000901b605a800480d702cc002406981620012033c0af0009018e056800480c302ac002405f8152001202ec0a70009016e039800080b301c4000405780da000202ac06b0001014e031800480a30184002402f80be0012016c05d000900ae02d800480530154002402780a20012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x15ba2bcc98d131e15ec2bc455d94ea19542ae4473847211ca315c39315d20e52167c66f0e9a0b3a311c39715660e42310c8f9163e240230fc1cf15860742268c4d1023502ee11e80ba8a131424540450b8a162a02227c44f14fd0d7e1af8a7a8c3b00043fb461b930a29fa30cc98114fd18564c48a7e8afb09a42be40f381e629d2307c68314e9181e3428a74858b00041624605814229cc31943f3847605521aec35d14f50d861b08a7a86c70d8c53d436786ce29ea127c24f07e50d961b28a7a8c0708fc38b4601847201d2076c0ed14e903de07b8a7481e303c453a40f581ea29d2018c237006107b60f68a7888a3114453f445988b229fa22bc45714fd115622a8a7e833708fc0cd41e983d229e22ffc00300c90ad611d86f2800f001c15a45fd84d2294a2f6c9ef150116164f38a808a0727c4540446d93da2a02233c9e915010bee2818a8085df08e430140098012161215bc46708da2a2a0cbc2fb032e311461e8c3b05de065c6228105187630f462386c9184e30ac60a82b717f2197c5fd42ef94ea04a20cbc5ed05de309c0cb85ff0bda17f415b8c1717fa0bb42d882ab05ca0af42e982d7171e2a845c845ff8bda29d46088c150bfa0ada0cbcc0f182a065c15b45fd97f203045fd45239c2e148c70c45fb87260ee41cf839b0406081454545f985fe0c0411645f79502288c3aa85a48beb29e40d581770561121653a85c9090917ce47b8b3d11f9176624f849d149617622f8c4010459174e2e98ba285df0bbc617441d883a3b622f7c41d1dad17b61778c3085570aac5e745b18b622f7a125c2471592092a2f5c167018609222f4cd0d0f32343a2f3ce17118e38622f2cd0d0f3e343a1f0c2a707c21ac408a45e39222154c47c882b0461178618188f88bbf35241538d468bbb346c6868adf1a1d03be53a80ef157203b22edc66b0f5d176618188f68baf0b9c22c45b782fa115a051c0a300e60ac20f7c1ef14f116861538a7909860134158448982f229e2229c9f913ea2a321dec4bf0342128a17ac5c1107d0a9e1538a7885e3122454042eb82d615c215fc3bd118e29ea15dc45314fd0ab626185a0851b08dc2db428988be0fba143c7030f261e1a137c86510c208c20cac1171566047207ec39f07362a2a07dcdd306623752065c8fb168223da005c2870bae09bc14482b318da0a3417882eb0016065415682bb189a30ec6278bf9057e03ec5fd8bf9187a30ec5e58bcd019619d453a40fb97a62f9c07e8bf918762f6c07d40fd97ea2f8c5f98c09183a03f461942eb85d6300c17a810518310bc617a810505e2307461a800b189d175e0d48c96850f32a465385d7050e32622ebc2b318d20cd41a782fd83523252159c2fd0bae0bbc61a82b305e2307a2ebcc4b05de30bc6138c49187a2b0461d42ef8566306c60c82bf056f0aa45ff42b385520bac60242a985de175c2ec82b3056e174c15445d985562f422ebc5b117c1174e53c8ba1009e2e7a2e8cd55000e355a2e7cd8f000a36422e3cd9d0606367a2e1ce4507ba391a28dcea9095a3aaa20ec41d1daa146c769441d883a2a022decef504d23bda179cefd00123bfa178c2eb18120bcc2d882ad17c90bae17885bd05560baa2dec5b117c50aae5e582ab14ea02245e641a9991606a464645bb87ea0f3a2dcc17303ea07ba2daca7903f201041d742859a1a0a1468745b395020f341f389e68b632f6c0508bdc83d730ec61e86e10db608d20f3c82b122216fc41f40ab94f2079c05581ea8b5f08f411945ad92221724414883e8b570b8417f82c488f33a3423c8e8e8b5321ac30586028b4f025c11945a59502279c5a189ee8b47017403082448a0f141c54040e9871a03a41c945a185ce113a2cfc0490629167610a82170459166e3448a748b332abc12445978342058c0fa81d28b2b09ac0b1824a8b27085c03a459189560ffc21b458f88c2118c119458d882a104c116458b894e12bc545431f87ba0c7a2c4c84f10b208d22c3ca7b1016242443189fb0b07224c53d45818a2e0ff4286457f84da08ca2bdc6dd0dbe2a322bcc993131e26344c882350dae1b6454645779d1a2654747457591a2235c11a457391fe2c844804571848a2aa4124456f82ca0fba2b5c3030939126624f8aeb093115a653f82df08c2159e22c8acd08a511c619c84708abf29ec4f38339085d157630586828ab729e426384bf08560c540f380df0ab302ac11943e790ee0f9a2abc7530ea2155641482308aa721d42a941e183c2154e41488f88aa3195c43b88f8883b3b4c76a841d140629ea27dc4b909f514ee3ed87550f6914c63e587b08a47232c46482348a3f2004293835e8a0b2b2c0f64501998a336a138cd0d04e2343a27dc2e7064113be20384b9092d079644d8a7a83c307840f2883e88ff11fc54544e794f207c456683ae89c7130c18d44e18dee1bca26fc49715ee126a26ecebd04a23afa26dc3fd0a150e8e70b83a31c3113667468e8f1336267411a44d586721412268cab1022d133e6f88e02899b39441278e52896f3b7c25b44cb87fa140a264c65d148e1ed2263c4bf0631099e1338ee8896f099c773442f885e29ea25ac98f131a2a32248ca1d142a2a32244c50b15b61402242ca750f96194434244758f261e32239c64f0c0511c628b850488d712fc18d44478a3a086428344458cba291c47e442f86c6) (ReplayFast.packedGroup 6 0x21c302477794fe05cc23183ea8ee305fc3c5476d9a1a1e8c68742bd9bf6382c70e42a98c521e0a082c2a9020a0af23b1c35900720aaa3aecdb31b8d1cfe65f873f19811d6653d8083074210ba39eccbf03fa330239dce1707663862377c2330d6a00dc37742bb94fe0aec57384568e7339bc7404735810209e4125473381421e0a398cce519d91cbe17483968c0b05a4121451b8c0a146c49a47299a1a1e9468745759c2e15d470c472782d210f2392c09301751c8e6b882cd1ae50f2671c83c91c751c366b8880d1ae5117e22f870c8e43032411647178f221c5a38fcb0910891bc63c986f08e2f1e5c54647159c1e388203bc0770c011c4e73987119d0a3a5215fc2bf04651c3e2e185b104ce17bc17e84b7069d1c3622e8a8a8e171e5411a470999da3402383c841166e210a0dcc83f0372211a380c5c50d86166a37dc4ab09311bde25583bc8de712c42514257897e125a0dec1bd0372181a12ac25504ae0ac214ec29d03dd1bc6381878a8ddf073c56281d48ddb29ec165839d06cd1bae3d78b290f691ba614987b48dcf0694116451f8a3e29ea372c71b0e3208c2146c5c105191b8e0ad86df82f20fca36eca7b0c1a283c36b46d98e32138236bca7b10161a5223ac70308e91b564a1894504611b4e3ff861c8c4b18943ca86d18f1a2c9c3c445298a52145c23646cf83fe080c1dc46cd9322264c11a408b811602360468a748a0b29e428283ae8be30ffc2f842a3944629fa14ec29d05462a2a365ca7b0d761ad4041842e8d8f05940e94447888e2a02362c221043e08b235fc2c905891af63ec87bd0f691aee0fa81f907710a6e14d87b48d7305dc1f9440f8822103c11641cb83962b440e646b783aa1ad60fa81f90465159e2b38a7e8d670a4c29d46ad8522056c0e646a58cc60bba1e4c3c9123229ea351c08714f51a864a4894b04611a7e7108e230746382c34bcdf51bf51a5653d89090b0514ce39b872d0f6d0e2653f845f0a661162134c90f04d21f541c4469394ea03dc55580f086a7398471e83528c8f386c71546419bf2383231fcdf91c1118f66eb8dea8c7736bc6e145d19b5e37222e3c5d10b8d18e66898d26868f0d1c67e45df99d233f22e7cce91a050c2e1858cda835306a465b4351993a32da186c1a919610b9664e8cb085870b0c2ef8dd885870b0c2e78dc485870b0c172830d06a235e2161c2c31b610b9631b82e50c8234fa31bc5d30c7e34a22e9c5bd0c7a34522dec3470c7633fa1a3c3470c7233aa1a3c30b0ba63372185c309068e331a032c01b003a000c1b7804302360c2c032430983520c2465942af8472004c19f82ae83530bdc0d48c9e8a9f0f74495425d81420a9c12e454d8faa09a448a89b7141a294a28dc7e50c6d13762a7854c85530aa432342bd855230ac15e85bd18850bde15482f70a3630b220ec4dd0839190e26e86428b87170c32146919d163a6a347ce891d351a367458e988d173a2474c46899cce39e2343ce671ced1a1671a83568d073854713467f9c26389a33ece151c4919ee7098e248cf337c470246779b9e378a33acdd11bc919b61a68dba858334cc16046679a6a0b02330cd0b1a3d193e6848d1e8c9b342c690464b99c633d2005c00b19a519260058cd08c8f30ac17b42a98c8e0aa4600464797fa305a179ceed05e50d3e77582f2866b3bb477842fd9dd63bc20cbc19719750b5e0cb8cb88017065c0058cbc85670b5c65041978c8e0bf41a78335032e0acc635464785ae3292322c2d719450bce77782f284cf3b84133441d9da21072321cecf083917be76585ee89bb3a9c26e45c39d4a13722d8cea10b610d5e721835686ab39041aa44cd9c7e13342e18e4a899b133472b45df9b82173e1618dac869b35fc1a643499afa0d22199cd7b0665171e6bb830c85870d442e385cf1aea0b0c6c245cf8b9e364a2e3c5c71b410b066a282c085f3350c17c42ed9a820bb22e8cd3d05c90d4632083510ba234ec2ef8d4a8ba317446ac46419a4a18fe688863d99f618ee673863999b2174e6618347995e0c260d48c9a85ef310415e41a98b7a06a41a3830918c630fc17b41a98352323a2decc290a372ff460942ab97220aaa1accb8f05550bce1ac82f30b7a3bea179c2f31e050d661ac851b0b7a3be228dc2f31e01137626e8ebb0a363ac226ec4dd1d8916c62d88eb90a363aba2d8c4dd1d850d5e1ab85c31c9d0d5e2668e5a86ab0d542e18e4c86ab133472c435386a6170c7244353899a39521a6c34d06a60b0c6c643538b9e366a1a6c5c71b510d261a4834d0586362a1a6c5cf1b310d262e38da686670ccc1a482c31b110d262e78d968667171c6d2430d861a0ccc1618d868667173c6ca430d8b8e368a160c2c1061a177c6a9430d8ba2358217cc35705f2177c6a842f98ba2357a176c35505da177c6a742ed8ba23572172c35305ca177c6a642e58ba2356a16bc2d7069a065c633833285af06a464942bd857a0d2418682f918c90af60d48c9085570bb42d882ab05ca0af416b85d28b97172c01c8a748c6b3acc2608eb486db2a0429e836c8b2708e404c859282ab08ec0d5817702a901d611c807b00e918ce53f853d0bad16ae00085aa8c6308ec1fd815d02a916a611c80bd013201d22ccca470bb5165611c85a88af709ac0b185990b29136e540851709b511c62388a8089c308ec270456f88c6))) (q (ReplayFast.packedGroup 6 0x29e2444c02b0476292c26b84f702de22244e988911112274c52587f0912329ec41585e311f229d4489808706c514c63728530911300ac52584e509f213dc2798755111121e60c0816f10f122260d2815b07e605fc444886f13be222c30d82e90c4522363ed8782911705e453c488987e627cc1518a78898f01342634883922623e2440c09f072521fe53c86dd109d21f615383dd0dbb29e402284bf0632014c215408d94f624244318a010db9010e02184d080e71f1430b860e805701cc0158a4b09e629ec431890911f20c0c0d28a79097e127425540898112023236ec6dd0c1a160c255880d086d21ee1518a7890f31f0c37287b090d31d3c50089f28ce71d5451189f2852f12241f9417782da29e2039c02b14f6218c11d8a4b09ae139427c84f70cba19cc33586710cde29d4118829710d20ddc43c887d02fe01cc2b880ad02ee20a43fe861d102a0ba41ed8a79071a0134050831707d2043c153887a90fb13e4279816107e606ac53c487b86de065243cc8630e9e280451189f282ef05dc53c48738086046a434c4f309ca1f8c53f817914f121660bc844e9077000c11a402b805612fc53c434b902a187214bc4bf14f1022e25980fc805700ac0458a4b0ac2158c26b84f309f20a5c24a834a906f0cc418b40c58f8605840624817902a205a416ca7903da2a8c0f743b5876a0fcc0588a7903da07bc551434b852e0c0c43c834b0e9e1f1441183b910d10d2e41b883b10f629d401b874f047601cc41681d114fe21f440f86710cde21641188377069610dc4fe86ff0ffe0acc4d9887313e521f63a7885f0dd521ee1f9815c906f20dc1dc83b507e521e642a815b14ea0fcc1228243015a0a4c1dc875510d121ce4b7896a90d3132442fc2a70b692166339883101e521560ad88538522090a428c65d122223e2427c04d0ab521260b08436908720a43694817902e113a420c71d093920ee106821101f90a5e0d2849c818b0a5c121402b811615842b184d709e613e424684870189009e015802703d920e615387550dd51d7e4f283e70e361ec21ddc8290c390ed60b68a78818b0ed4253815b01fa0a2c12680c50b690ed641b83f3077205b453c42a382f20a8a045c23b149615842b184d709e613e4045848d090e129c3af83bb0e4629e41da883b010e056c1498a7503aa1f14013824910720eba41dc83707e605b41dc4839818a03f21ddc3bb1046132415385b507710eee0438a74876b07dc35a83bb076a162a419c2a10561022e27984f91072292c0458723034a20ba045c23b0ebe022c0438a7507a219742e485cd0f6229e40d188329073208c1dc43ed94ea17241f6483782ae0ee241ac941144227ca417c293105d20ce0fc861e906319740918a74905f056c07a475f8ebe27940438a750cba178a416c17914f1209e04f8114904b132415383ae904706940ab83f302da29e2410c11700be044a40fc67107cd207651185848de7048404a811884271294379420b997e33041058213046502ce12180b3048d206e092812715152066096823289972a0428b84ca902701b4033824087f32a0451183f890230bdc334435d94f60d74576835e901f244c1ee89008e1f29e40b981f503d91a1611f82348c6b1edc59087b885671a84369416b82d632b453c8c990e7a0acc65a8cc8879318d4387435987921a121a9c35907920d4a266c3c9099919160b586448b8f1c342e343338e1a0cca1a4c70d069119b6386866c85af05ac16b42ab82d60aca0d4c2ab02d606a20cbc16b032d0d1e0b582ab068d16f60b582ab0b790b0e155816b0e1a0b0c6f5430d855605ac186463782d60aac31b45d3855605ac2e98d26861705ac155830a861305ac155830885ef05ac15582f6820b05ac15581048c97002c32545c38c6a170a20ec6350839190e31a86428b6318d42d8468986b21a22343c3590d0d0d561e4835486af0f2471b835690130d64731480786b2399232ac6550cb208c2166c80d059a29ea401c2330b1e0b2c21c40f5839a00ac0e9404987b6046408b809b009208b2079c0f5153e03ca400c86910d608c23fdc4bb02f20ac23fcc4bf035a125a3cdc90d0f351fde68682831a1d1fd65408755144a1612364cc3d0d9230ea15eca7b1bee0e8c15e47f38eaa14ec3ed8b290f5d1fc641587ef921223e2078ca7501e22aa407a47798a4e1de23f6cdc70fd736ac6d947e99bba36ac31d47e78c6a3a1c3bd86910c8616c43f2c2670bde12dc3f247638f0a2cac3c142a98fb61d4c15447238f96021c53a464985d20c7a005c16b0c92002c39e8caa80170b5c00543599cba100c72f416b98be05ac63042ab85561d8c53a85cd06b11c36386872314f50f2671d8e390792247453a47e59de60bca3f1ca7f05ce1f8625c844e8fbf00d425587d982d207323eac9e113be18623e6c03f006600c2156c2ad14fd1f261e283c715151b1e0fa86c689c70b9c27146ed8eb21bb411947bf87ba24941cb47ad85be0e743114669987a04a461d46658cca19a411847a980921e8601a80308f3f244c47f479d944a15241cb47018e0229d23cdc6170b0500f6019803d006111ce31484728f330b24171c2e305890f0e09683c304651e462c783ea8f1f024403b450f8a5e143c286478d817208ca3c0ca230de11c7e38f88468eff0c9c119477d894a2a2a3bdce951d2e109c73d8e808ef3) (q (ReplayFast.packedGroup 6 0x9ae135857e81d7113c07584568efb21b443882308ebf21c431682ee891312242d045e59a1a343c2f287a715191cbe29382cb0b750ade0928127056e0dba351c66b0d451b36254877c8bbb34742ee8cf91a011afe48488630fe2154c11846ad867215042c046a390de24942f9431b86362b9418c461985c20cdc35f44f394ea1f4c23244c190c61fba23fc76d0e5208d2232ca7512221724303444590c6105e48688f887a33a34747847908fd0ed62468487075d0aa6016805101d9084644a88fc841b08341088a8a852f026c30041bd817a02fc116417788ca120453f8233133620ea062c8071ce5023617386228057056c1e883b509ee139427984d7149600ac0de8755052e13e406283b5037a00ac52584d709e6139427c84f7011a218c30a8755034a0fcc114823b07ce222c0bf81a5105621bc4ef88fb07ba0e4c1cb82e901ba1f542608176818b111430c85f307ba08ec15480c5082e022453d87f104620bbc050862d07250aa63d886e50e3a29e415482a307e518660d284ab087a12042418233006e1ab22bcc2db072d12d625f82b0888b08ec4318a7b111222443af84178e460312206c0a1072105de0bf80a1013e05dc3c1885f046502361da808d09ee139426b802b037a1d5427c840d13fa27ec3518854881b292c2f983dd13e619cc53f8a2505ce0e5a046c4f309f2058420684f909e6135c0de83d113c2105c11d882b046205844e88879095610dc21e810d101a22440464417876a292c4f084f709ae00ac0de822911f110364a0889914fd0f461da84f709ae292c01581bd0452154a1dac4f709ae00ac1da822903790ed6337823b0ce208c441484f709ca13cc26b802b076a207c2b983d102c213cc27c887c87a30f7430e84170e5e122453f422992121a8c40b42278aa623e4415840c8383021c2c341bd852e00ac52584d709e6139427c84f70eaa05840de8a750cba069444e83f302fe070443d87b5045229e41538489011205b448888a110de218c311859506c2186406e84c1044d08a653a865d04761ec448883d1114206641f342278b6a08ca0e0c3f30f8a1f443e58249015a12ac21e882f090208ca0deca75122229d432e81a502b60fcc11d81bd14ea056c22281a507e605fc44e823b0f8a1f043e887cf048602240e08489114629fc43783e7044e15e411484b4844f29d42df86590b35070632e81a507e605fc11d87af14f20554151878b13e6089c1f388a7036223ea0dec7b1114212241f3886314fe06c40cc860f0c0e02240e083610d9a0b340de8844896b16543ea44458cba069411d89d313ee27f4488844511421f043e882430112225c491891f096a223c53f48a787ba055436f878314fe02844c683710725228e32e8445047612241158a7f096a247c44b48a18cba23e4181844507ba06943da8a79054e22842ad804c91431974222889591f20f7444a489f94fe12ec22b4297949613cc14b889d09f213cc26b829702c221e40d284ab07e629e4244816d14fe250421e8437021a08cc35a803703a1227653a81a513c221441818a79097e12ac24e489b8ce219bc1184899834a223e24483f2911329ec165861490fb06941f986710cde0ddc2448a7e90f3278c4ee89e10056292c26b84f309f213dc11d8a790dbe29fc4a682a904621b9433887b10fe21a8c062484f810e022434a42a994f206ac1f9817f02aa19bc15485f30dd60f74153887901420bbc044881711f20c0c43e884e90f30f74026882382262ae408a46df83561b7a40bc91312120d8a30dc67110f10a5e27b84e5005608ec14b881f0ce219bc11884f309ae0ed430d8817082e20542448a7e902f13dc26b802b04760a5c40f86710cde08c41da88290c39192651289f28c371654414861c882f165440b8815082d16561748622876b19c411d866f0462197453a82cd0ffa185214bc3b514ea222401584d709e6139427c84f711320ed453a823b11120f9c0158a4b09ae13cc27284f909ee056c4118297035629e214bc7cb07e60a5c43d8a7f07e605fc11d83e70c360ba43118815081a08c453c816d0c5a0bbc2ca8089085e244c47e85e10c91208e44d81a507e627544e68823111e069411d89fd0be6178c42883dd06061924149824301120bbc050862d0725223e255843d021a08cc07a829309920a9c53c86b5111d226e3aa81a507e627cc1518a78913306940ad83f310f60fcc3aa817f04760f9c2448a7f0c360ba43118815046218b4177859501120d8244bc39101420bbc2f1439187262b941c8488f808a10aa324c3dd02fe1324153848914f21b7430d84bf0466040c32443b582ba223c1da823b11120f9c52584d709e613e40d283f3101a1d3c4f982a314f1225618186dc901b2154043808914f6203434a488f876a22240158a4b09ae13cc27c84f702b6185411d83e7121206941f98553081a27cc1518a788c2b29ec1b38aab06c10ed611d888907ce00ac52584d709e6139427c84f713aa27341da83dd0be50ed652583b514f2058411d83e703560fcc14b817f14fe185430d82e909821cbc1cb804d046218b418a82ef111e17821dac23b07ce29ec2f983dd112a2aac489836111f20c0c42a89fd0596224437587c3054e1ec453c871d097e1b741da8232912b29ec04383629127013453c472f902a1cba448c1a5095605741f783f3015e08cc01b81d10d6a) (ReplayFast.packedGroup 6 0x1e4c385497f82ba0fca4bdc1690a3210da161c96911b6252c6df82c28fcb25bc32187e492f309c467c497795020bc410d834292eb346467285de92e70ce447043d9877229ea087c46d16962382028c06f00a2043a004c3d9001125c65408863115524160b4890492df25bc53f8edb145a3b724b7cedb0a923b722eecd070bb91b3e15387b484031b3c10080fc92db0a0c13fc27f04651ae60ae86b892d333543ab8cd6887710fc564843a92cf0314742496595020ff4540854108e11b9e1dc8360834f069c37349638c72171a4b0c395156e0e5a4afc3fd0a321c9a4aac94b184e19a4184495184621df430e47a782c2055217bc94b05ee1e9a4a5cbf901822fea4a4c90904de18824a3c55b1b950eee43683ba8e4f12ac39344478a820ce428e83d315f6111a3a6c09d07191d2e3a5874d04611b261fe866085ef0bdc08286c9184d24fe53d890903c9103e53f840f05ce216228ac3ad11a2145249ec039108924ee11982cb079d24e653a8123125524de1d080950c5524d61768d171a5524ce19b822c8f5b0ce43d64931871a2bb41c748dd857a13323d6c3b90f5a0e4c342c095046515fe2bf8a7a86cf057421b406b86be01ac1b3417b82f618c2176c8dd05d9171e46e85c685f3237417c466791ba199a160c8dd05810b0e46e82c28a2b1a1411945118a221454465492f94fe0b9c31980af089d15f628a857c925b0fcc1a183d2925729d401b8692867b0cf44338a7a8aaf20ac2ab464990de1922494c3f508b712ac24e425f84c6097c158405982fa116a02ac05500b20e3248ec0ad0465246e1cb80630719246653a89170b92183a48ac4bf09bd0f2e54088630795243e5408a4710de1612485c21d068a026c03a47319a3617742f48730827f01340ca413d827e04f421e49058a4e090a3a0ccbf0e8233020bbce8d1d1e26740bb49039ba6375407d877e91ff001411a48f58ce21fc23f0ca7f0fc212e4057845891e712e422d487d810221f23f0c7e114fd19ce52386728d47291c35148ef812604722c4cdd30b123752474c4c311cb013418a42b58e0a0ad2470ca81117a161246fc52b0a2e17b23cbca190f2e1e1a46ecd39052634da0cbc197195a32d246dcde91bce0cf44338a7a82ef3a340bb8e8e91b314ac4fd836291ab021c148824311a72b6412048cf9212244c40b810906bd23363db88f30f711ea60d387a8855f06f415748cb83f607dc5454891846609ac04288911126226405d445194fe0ab426182e715ea1142464cc9906a23324665873d19560b9220bc26f082d231619c85a3082e29ea461c7fd04de18723ddc6510f75230670e8e1f0bce381c31f48bf810e090a45ec33d10c629ea2eac5d5063108162e6883e8403080410283b8917321bc49288f690af343413f8d0e8a4b14942be466195021464284464d8cc219346868d0f1a0a2b7c67c4807867a17ca386ca4b0f65140e54084671666140a344c0c10f611a1e6e988571ba9022e25e808a853b29e41cf839b0d760a721acc3590d110d5e1ab868886670d5c34342ed85da0cca16bc2d71999065e0cb8cce8d13201c344434d900e39d21a4c3490e1a0d346de46dd869236e22adc3491b6d0d56719835488af1b742ad42e3802a0b8a113cb35044d0ace0108456830b061415946198bf208b42f8861890d3218c43447a9817e1ea23fdc1ab0ff5147e3fe851e8d4b1d3430686a48dc7067437148b7950227ec4a089e88b6f29fc29f85b6855f0034157419f808e067a0bbc48302ed0ffe1ff8337059216aa36fc40b0dbd0d463228350916b243432988fc9163288428148ad948e2142455ca0108d922a6512846c88131024205822c914f2a042c682fa90d3291c43448a3880e29fa37cce3106a90b8e20782e28cbf1be415a4369921a0da2060c0c10cbe29d208cc1191546046a450c3590d0d06c60d88168833f02fc0cf87a0913b191c41d8a8a86170c2418585010e7a32aa027c04f14f1047608c8aa50239226602e8061048d202670e84cd901238b426648978f96217a44ac9090bc10e061c08e06912701ac03882469123019c0368246911f29d41b98b050b351f563ea83e091171d4c3a8823090fb008400f801904d6115a43dcc3d187604ba408c5a311f2243440848798526217e3d98b310f6120ee6e9832f1ba9191e6ea832b1ba50d4e3238352905f0de470344d387b6013408d41b189a613d40d8883b00d2090c148882e8363292c0d885a30be520ee2b8882f8cba29d22d1c8670b451a9e06585a3867229ea0d8c4f509a6292c0d88867102106c60d8808100d2092414980670b460f744178a74836313d42698a4b0672090c148824500da0a4c53a83dd0b4629ec48688f90362090c1488a750b46182c3a982ef11260f7412182450dd201b415386a7022906c63f78b310ea21ecc0d88829046120be3f7882f0ea22032417c7530fdd204619c8a7a901b21442aac82b0aa91fbe3da82a70fb629e402681148fab013453c450995020bec57885088f831f5c3e087b48f5f1ebc58c87b6825304a436d8a748e8f195c30487470ebd03ce0798a74821f043c11947d3848601a412443c39c2e0f0c70c47d199f217a46808d1688ab29fc25d845515d2227a3d3ca7518222042389c8070e251e6e74a85b08b7316e453c41d7806e07e40eb472592022c6c47b457f94021e6a22bc36f0e49)))) (q (q (ReplayFast.packedGroup 6 0x20e43aa87b10f9629d44318895009a12fc1ed890b104602540158a5194a20c524cec3db1339296e38e849694b312fc3fc8a53092d295e0848396932f265c7464a55948e19ac3f94a53835608b2528c0c7045a06b422b41ff83fe080c1194a4f88da2d342334a4d8f622c743db4a498f8a291632e87b093d3345c17c46c38f4623fc4b64659820a0bdc61389ef1821144e28989e880a30144315419b84ee066a2e2ca750b8a1b0c303407394ea1964039454f94ea245c2a74a439502291c4b8495594ea30444aa4a41803628fe00c801d0ddd28f66ef86789477258c2f485c694732a041fb853d07a528de2e383470bd2258a51ac80b107d28ce1fe86fa8a9f153c13747d985221f62518c4ab02d2149c22045038d42140a179c09b0c55099e13382f2945f028408c4a2986ee19ca513ca47144221a447c894f129a226a09ac13518790d5670e8354943f12fc53c476d8eda07aa50ec6dd1b9518e601b861e8b5318e42c4457d844216a214cc2990af908c636a88430461269e4fd89a6930b36d46d588c2910315044404775817a26121a7c7430e161dd217ec2fd069d1d362a0874c92ef291c4fd864886db14f44bb836c851f0a3c34945bf8fa226fa039ca75122e16fc0394133987a30ec0f58133000a223a50dc10505c928666ef8988848f14740438246942f36ac4614a15921617ba406c60b101925ae36a896a94270ce407e8392934f250433949858136046a4bcce111c41230e2e8898b1b7e18ea2e3cce50b7a258c4bc85c68ccf0d3474284271d2a1a444d3440f8026003c20742af8026005415741879052061c46143ad82de0eb21a4c66706910b0616083488cdb199c3364335858219b2133c26706690bf613382fc8cf3261433c498f930a38024c4c9851bfd0b5e16b8988832f065c4c442f99a620be24c3cccb130d24b62a48a2d14fd166e2cd8a748e5f24b454046a58d4a29ea26ac4d51501153e4c78a74821f043c5404447888e2a02171c01105c50ace00f82b2830b008400e872e830306040c24405880a153a32fc9450cbd1b3e06086ce921702f448543eb87d629fa3fdc7fb14f128463a889450e0a1b624b7c96f0579283601b812303f201042ff499f9036267c54540438246010a505c2910b9d26464c88e8e911b18bc4464a078a320bea162c2d9058928161b781168ba71bf474a4079811e01e22e3c5d30b8d280e04280ba8dfb1bf47464997932e3a3a4ffce951d92269a302cd23137d01ce0398a748b9f146430243c98d160f22280c5010b9d27de49c83b893e3074c54f81d082d705ac4c348c99192261a4c5cddd131527be32887db13b127b615387b693d70dbc08c49e79b66279a4cdca79195a1cf416148d180e20e3a402cc3d026630ea381c3db0e051a9640288d1127d0eb60c183ac887f10fc5628438826f18a43524135987604d409b42358c4a1bc411a4639847e240a2d7c6390b8d0a5e03e829689073a3474784d9090612042d746b983d6266a2a7c19d0d7108ae107822b0d32153a4d5ce850fce1a447378e6b0aee26aa2edc7db0bb5268e0fb89a28e8b0d347424639938618e232fc7450cbd06d60da860e93d314bc1e949a5993229e4656873d1349279e6e389cc8753385c70c83a907622a2a4f1c03703a9277e69782f893b31d0c3e287b493a733244c34703868a1c0a26ac51d09a91d361a2874c939f0d0c171822c939b376c4c549cb8102090216ac2a105a92726377836f1341271e2978385103604624d2c2e50a01264e10d821d04591c460308071072113d61ee857289e3086c27a84f08caf1ad438888ca807300e441f43ad8cae105a106ce171c320eb41d883a904191c0e04d838c8dfb269474746038e06264c37e87930c0509161228ac3048d27162808cee938714042ef48d787720e5a28ace171c321cec46b85149383376c4c58dfa864f374c1938dd48fd31fa44c5447f911e001423f49b5800a07aa4bac0c51d9226d2176c2ed19de34ac67c87d11a0225d22d3ce0b10110e5e1cb839305b6169a4dfcd2b05d90936030824c937b14046778d0080f301e430049bb872e246c40c49b985c20e324dace8513573a544d3c5b10fc904de09b8a8a89e3087427889a7045926a60fc802d0c3d269e17082c48e2314bc48d46378c6e171a1e4c711079126962408483046525be6fe8e0b118225bc70e49a3851e073a32fc7050cbd268604a8118933f0a7c08b46b9843e1ae22f7c5ef0459267604f882290931464424499b9b560b0a31ec63b0c7926660b083f2836b06d41b940d58b9a245c405883e81a7035406943ad8e7608cc70b83ad1c311fa66df8db51b8e1fa2069c0d3039911ce3058472911f34344b68d0e89c31c14270459b911e166c2e681cc9323265c4cc8a8c931f196c2df860e931b025435a496f874637d22f7c3430b5512de2f784b692d314ac50784369297216c49288b491b714ac4fd8436861725a44a5830a8fcf25bc3f343c992de0f2231ec8db0c7919e646d8678899f236c26741a9929606a21a3c94b12d20d1a2dec94b12d216f2186c94b061918de4a589690c6d174e4a589690ba50c264a58308820b252c082450192d21402325c9690c95002e4b4800b19c633da133c96f04cd12de4b784b69317236c6f6498992d233824c3c96919bd261646d8dee930714ac28c846693030a2c0fb81d28e17) (q (ReplayFast.packedGroup 6 0x12fc3aa865516521c6c38c880111520fe411c866f0be60f74331804d10721ecc3998823022a1192454c4bf14fe0b9c02683db0629119609784648cc7198c3f94503950227ec2814655804e2a043aa8837115201341ed88ab0bee253c4a6889b10721ccc411865514e91cce1ed804d097e026c04a87b28cab1f2c32a42cf87b6013413f836f059e134c1538732915712fc1ed804d14fe0b9c18a48a9906e009c54087550bb51eee3e587ba906f009c5238a808fe32a043aa88a88cab19543d8473795021d3c455472f8f9a08ca386c1a112510bd641582f48bff02d412045cb84fa15c2246c9ed0225116e45a8240885b00ac2fc441f854e0dae1b5845687ab068422d43ad924a19ac2f940cf94ea185c1f64027804e0ff406787cb07aa0c0c4778661121a197452588f9075a2184372853116621c321eac0cf07fa0b3425f891703421724502883f095615aa1b5c0951045033e1ed851907fa013401382cd097e29d448580cf01820dac18180c911de17e45288661047626644848a4b02da23e447d871f10ce2184432855d07a61b9453083d5012a0e1441b823287ab2ae406083e10e6e1c321b5ca75019e02fc55c80c112160f6c1fe804d004e0b3425f8909062a031c52881bd1326281411d86610aba292c47c88fd0aae1bac15387f107c1033e0678a7512160f6c1fe804d059a12fc1b58303019223bc2fc8a51133205b453089090e3e01341b784d3027e02540ec8233066200dc2ff436b804e033c53a899d0ac2158c25f804d07b609fc485851907fa0c54063836b097e01341ed8315018e29d44c981ad0f410dae528842d0ad6107c25289c707a60dac1bd84d302460f5440d442d897e0ff4067890b009a0f6c013899d12120c540638a510a32127425f82cd009a0f6c18a85610ac609fc1fe848d095a1294216883f138e172c1e9803106f60d0c39784d302da0dba1eac8b507a929460d68a52940b12b424e499d92160f6c1fe804d097e29640638314925f02bc05c882c923305fc15848ed8f8618d245ac28104fa08ca371c21b0dc50cbe39e89d286570134197832b133d222e53f853d125d204602682a113391fc604a87b394a206ac22b424f824e093a3c2ce9d0b611a663c28b310f0d0c7e338866f0461033e01384bf063e29d43e586510f66219c0678a4b102222d4414891908ca182c34c87f0819f12fc013831f14ea1ecc06783fd0cc20d144778a588f6714641fe86510f961ecc52587db0e1a1bac38d8719111620a420b47b385f623bc3ed87b28637012c18d47f18dca1c323d9c7b30e3a125a3d9c7570f711cd617483148def14e4545437d94fe14f43f1437986fa0de418a431f863e0ff22aecb4110ca09bc2aa82f4863f157401382cd063e23bc181886510c21b945a0866b0cc2292c2ed87db11161ecc2e08737107d0c7e013855d10ce21845a088650dca0c7c2ea8a4b0ded175643288610dca19ac06585570bb50c7e16684bf07ba23ac476831f0cd628142ed888b0baa26cc17a45d58a3219ac2b185610fe2176c43c83d30e86222c29785c1051a20fc42285d5095a0cac197833101ee1cd45454a058fe2198239ac7350465252610c854107a515762ae83fc801314e4004455d8cd6009c2ae889514961984477c21b043a17e244cc7c30e961ec22aec55d097e1c7424b8a4b165219ac3ed83210f691fc63ab87db0dd5157625f855d0342125a2aeca4b0642176a18fc0dd02060c7a190c7510cd61fc42ab89488577008c52b402787fa291c0138b290e321574523886314aa009c38e804d097e0aec06087ab11320c0c484890107ba298420782a10641226652a84bf009a009c38e8719057603043378497108212b444d8001059a24242aa883f0b9600c4449455d94ea243432e86bf0b921572379c3770695103e0558a04859f09fc50242bb948e218c52a80270e321c7402684bf112a20e424b84d709f2291c431889507b61afc411831508ae028403080c710420b3c2b880a3037903de0b38571018610f2013c0f714aa218c5238909004e0c0c48083dd05760a9c1508320857724245238863004e0c0c48083dd01ee295432e8a75009a030408b84bf121617e40d580ab05750fa60d5821b02f22662190c65d14ea12fc48585f90356086c175865d14ea03040268a61133205fc0b683e906de028426942eb94fe14f420742bb94c20dba013c0f70cba29d448583db004e013425f8315018e296213fc0dd02060c820efc12111dd03de0138a4710c6225425f81a1092d009e52e87550cba29d433780c109f2135c27284f714aa01344318a47097e242437982a70f6e0a4c3e182eb144a009c15082a7097e020409088990fa6092c08c842d08520a0c27a856b0f1615540ef87050575009e015827f060612542fc84f500f601d453080b304ba03fc119802701ed224e485822d0056048404a84d28e23297c53f42eb8cba29d427c84d709ca13dc48582eb005617e413f42eb8e2202040908095112602ea13fc65d14ea242c1ed86f305420a9c27c84d7009a00ac13f82d114fd09fe3aa866f0ce212fc1bb8a23062a037432e8a750ce2030417480c7030e08b444d81ad0e0a0ad43e6878b04fe0baa379c65d14ea030452a86f294c30374081831694bf05cc23182ba92ef1d5435089768de70f6c48586f3005617e41ed804d097e294252eca55148e) (ReplayFast.packedGroup 6 0x10c5128923123e19bc3388977009a12fc3a78a7f0a9a1f0c484802707d214642fc816701d61eac37287fd0e3e051c04c8a2f0f1103ae335804d018229fc25f848d05c603ac0478831095216ea137c2eb0461061e4b885490e221f8c2b482a3030d08c629e82e70e0617e20a2c1451501061e2fc836f0ee9051e38b884d0571051609280b5019e0c04013826e824b02d41818327024a130454083fd016a0bfc1808327060604942608a81112a219443086e510ce242401384650916217c3e58a75046228542e08849136628d2092c327024a100c1fa8a7f0bee02d432e8a750602242c2c64125816a19ac026865d14ea19c433780c112120bfc1808303064e009c25f814710c61a141ee812506ee1d5445585f71306264c50a889304760584424889b0ffa10e4254861d0e3e10c4174831706560a940044125816a051c431868507ba19ac026865d14ea19c433780c112120c041818327004e12fc53f875504de0b9c0a2838905ba197453a866b01821dd404d88310242049409381130b1e0a940c342dd8bf208ec0b0817911361f8c3fe85490a861c7c23688db09520b720f9c09b0bf1051e05a866b009a197453a86710182242417f83010606009c25f8a81132608c434283dd03e614643308a150916158c2b0823b02c2212444d831f0ffa11042b882e90e3e051c16ec32b062d07ce05a80270602197453a826f150103ae53f804d0f6e0b8c153836f022e0b74296853703e60c5a04cc12106de0c8416e8316808729fc02684bf02fa134402182a10b6e14fc075812110460264119426f897e0bac50a423184de08ec50a411794fe208408b812306de02be2c782dd08b1026604c8a51015d059e0b38463087102d605a83270462100c1fa85f714fd0bee1ed82d0828b2a044fd8144846312fc1ea41f3864a206a0d8c16910a505163508466816b02d453a87cb064e051432e885e828b1c6c38c826f0ab902d605a8743016a1d443aa851903e61d5c19384bf1212155c0a28867120223e4060889b0ffa08c42b1856107ba146402681b10e3e0c64190832b02ce172a118c3fd0a11051605a87570eaa146451c8a7f03e60f6c1fe82fb0ac60f4c2ab84bf0342281448487530ea20134193802706620f6c0268027097e0304338889b04de1ff4454873504620b6c1c28144866323e4430826f0dca08dc2e08879142a1c1c4cc8161063205b43e9832186621dfa0f9c3270cd602d40f983210aae1d443a9886104de1b9414686ae83e724242ea88fc816b0c9c05a8a750f9619743d8871b0e3209bc2ae411d86de08cc047811c830f1b3421d40df82ce10dc21c847d0d9902d606f84bf07b602d4026837b0629037e1ed841f0a3201340c383fd064e009c25f8823054e0a9437580c10172051205ac0df07b6107c28c804d07fa0c9c01384bf062a02d406080bf0dd60a9c4118095070a2854278802b07a501e603c822c816b12fc20f804d07b602e406f85630c6a14640c383fd004e0514255843b086e212405a80950e5e28520a2c82302320a7c093812306de059c21b8439028a1b3206fc4bf0c6a137a05cc0df098d02be05c80af03e5051623e8147028a11ec1b78663046518d61fe8027035a06ac50a42b586ee0ad2218c421028e15c203cc993037a01e220fc3270cd61f6c37542e3809a27b408b40df81be0c520c3c32705c61c6c38c826f0aba0b8c38d84bf07fa1c744208423064e10c402681870c660f6c36a866f083d157653a880d07d9061e21882e3097e0ff438e8841095a061a218c3270cd61f6c37542e3897e0c9c17187c3009a18d421882f50f6219bc30d83fd0aba1b5424e84230c65157633786d904de210c44d443185c60c9c5248a7507fa009c0d581ad14290b8e4ce83271232261453a892907fa12fc4e3804d12b2255c4a9851907fa0c9c01384bf05260b8c1fe84bf0cde19c436a849d084618ca171c6eb054e0b8c4a2849d0862157442785f304820f744d3882285c70a9c026851907fa12fc53f83e905c6213c2f9849d07ba10c441189a70481271e3d8866f0ce21b5424e84230c65269e030845685c729fc43382e3037a04fc3bb853d0ad20dba4cec327123229d401383fd035606b450a4985864e176a494c3fd064e009c25f8929095a12740d681ab123229d450a4929809a0c9c25f8985133a1f2c53a89851252061a4cec6350f6219bc33882f50db2226c137884292331f2c52248439212155442184f506d70ba418a42f5854e24620c3c80b12120bd40268327097e0f6c454873505ce061c53f8a1111360daa4c2c02707fa06b40d58327130a1ec432e8a1514e926160d581ad07fa009c3e58a1514e924a619385da8f771f6c3aa87ba9157218c4d3441f883e1baa3d9c7db0f650dae37582a706d522a602683db062920de3d4822c9003216c1d647b38ea61baa193ca4715020ff45238a811496009c330821d11de086c3fc85ee81f727344c2832701f6223c4b145f5854217d2342c303121215ca232c993140d009e25f82cd004e2a042328303148e218c4848851098218842b9871f14ea0304338866f07ba0134530875507f229fc17383f50eee0c5c1b783310d0a134a3d3ca810e9e291c1e54231921226cc17a82308e672a043a78a01149d01662a38058842b08543d3405985ce0162331c08101751956116859d0f4d119641b80271502))) (q (ReplayFast.packedGroup 6 0x49c3a782b30956288403b836f10d2059453d843d055e11dc23e80be820301f4157810101e502fe05f822c808712fc0d0828f00ea0b343a7827509ee13e457d8a4b07ba04244378925030201345308043144212ac0e48a4b0212010c2558925009a248c48f886f07ba06841478075059a13dc26b85610ac62bec11d802b02ba045c4a685c1113622542f08a7b1226020c1b18063076e0efc41188cb107227c208bca21009a21bc25f874f0ce621a453d80830ad60d2c44d85711106114c1b1825100c60edc1df8117104507260de807710d227cc53d856b069603fc05082af033317e441b40ff8e9e03fc15382a10ec61e24382876511361ed207fc1a1081d01de026886f097e06844a7894d0b82226c44a85e10bf229ec489807700fa0abc35a80f301fe0eba08bc29f1515010e03a8109097e0f74492804d14c20684147827509ca13e457d8a4b14fe010c27c8075059a0a3c084886f13a229fc02683dd097e229417582d106be24fa021c043037a118a021c04d097e0b343a780430c922894388811706de0a9c08c80a104ba1d8c3c4844f0eca0ba43da87b70776072444d410987ba0a3c03a84f709ca2bec525819913c20a5c33581090a760a4c3e181a10956290436385c1046622542f089130eb10a5e4ee89e113a20a3c03a82cd0e9e09d42728afb14960e4c53d86950c1a0a5c47a8376852f204425f8a7f055a0bac44582e702fe06f438185f9059d06661ee828f00ea13dc2728a4b052e19ac0cc853b05261f0c15d890914f6139427b807502120f740d0828f09ae15842b182a901061bba0ccc66b0a760a4c3e182bb0f860a4c0d08199147d0aa64848a7b1222244c25f81a1102e08041dc8037008a0aa40e7848b06310a5e25f828f04ea13dc27285610ac62bec40883b3051e12fc13a84f709f22bec00f888b0056288c4348a7b06be0a5a1d9c39314f6218c500867314fe0ab4175863305ce02340bf81bd056e0e344dd86a500920284001870b054e0fc21c9c27509ee139427c84d10baa00ac2fc829686bf17542fc42bb834211ea0ccc10907ba0b343a78199059a0aec1cb88d7046629ec1d98863140207920ccc2330bb61f6c3e3892707ba1d3c48d82e714fe288c4348a7b07720e4c050855d0f1207243b281390ce623ac0cc83e68213042406e87be83330664422428f80ea0b3413a8afb149629d432e8a7903420a3c0c0886f12221704181830111f60f743a787c509920a9c53c84bf09ee13942b08563009a172c2db80ab0bf50606488865d0bc20602147ca7b10c615fa03ac075051e01d42bc8075122613dc26b8909010e0d7a2bcc91114e90a3e4848a7a80eb29e403a886314f6139443784f707b6134401581a1097e01341478a750b6e1ad435d8578851f29ec13a84f709ae13e430a829706020a3a14eca79097e06842ab8a79053a0ee203ac0751496178457d85c114f106062e08a7880ef023c03b4075830209d403a81a709562bec50f849c879f12ac1b340758cba29d406084f709f2026c03a41818cd6197453a80c109ee135c27c8afb14960c0c245857309ea17bc0c0830104ea172a0c0c3cf0cde19c43a7823b11360d9c0c088b30be90f3e2fc82af0c0201dc53d80891402289c36b8a7f079e20c443945f593fa1a844f945ef860209d42e5830309ea0c0432e8a750cde19c413a84f709ca0e441c6828f05ce29ec53f8a011451172e04a809b0b950a3e27c85d50742172a05fca75017e00d4545881b051d0f3e25583ce8bab026c1574297837a067c14b822c8b9700ac116427595f609d400b8011002a17ba2e0c4bf07a90ace4fe85c084eb03240638a79097e172a139c2b304e609d4545429d82e20a722e5c3db11c9170643788348b7712b424e45b78e9e1f1441245718f7a1f5c3da455d8fb61d8a2abca79034212fc067454d922203be53a8291006e03ba2a4c28b049114fe25f83d48a4305a42c842b994f212fc02685f4828f1f543da4139828e212c15c406f94ea020c1e2813901d9017e037805f072514263228a79195a32d419744f199da341c39844d1803e006404a83b90725131e53a8617121a0dca034c07100d20d8205dc3a1012a048405d449b895605a435a81a113e111ee25586c688c705e44bf445b8a42116a21cce9505bb16c416e44319502291c4318466883f129c24d437b82422682198c9911d19039607080e503990cae03d81b0864f0b2c35a4325984e19a4186431f87ea163c393431d8be21952171c3f50976127a16ec6430fca12dc52582fc85470c5c575831c84df003419f807f0c0107ce05086a90225061e5408755103902c605480b11059059e5408a21121d051645e839d0c2904961dc861481d70a443ef40cf83f2011428240b59cfa199c53f4099824a009c20187a707f9009e09283270132061c04c80b5024a24241818327028a23e4337867102ce02d419381250f862424181814511f2033c3a180eb0ffa19c4337809905fe0c040138993142a058433085190916110421b8969132a1bfc4d9896a830f2a04431873282cf28045144145816a219443086e5064e04943e1874310be03ae1ed866b009a19bc06086e51136123411d81f2813302d409280cf06060c9c53f81450982218c3a7866b0d0a0f740268187016a29fc25f826f016a0bfc1938303028a13040608125019e218c34283dd0cd6) (q (ReplayFast.packedGroup 6 0x17b22c0c3db05ce23a22bfca7f07ea1e422bcc7570af110c65108431165e16120c0cdfb030115f6266857b874638722bcc4fd0b090a3638d828c8adf025c501456591ee1c9448080c1122601da1adc2330b1e0d6a074c17f02fa1e0a02fc541013e0a84074811500be08ca2aec3010ff1156648b8a0913621f3c2fe42798976101c24f400784f2001a2a5c4ab0add01de53a836f00ee08ca292c3e71501148614887788a2714bc37b416582ca07d44f8421f843e08842fc43d9803e006445e886307b20e4227bc7b10f6a29e4153804d03460ac2272c02b0b010b5e16b8cbf032e0aac64c8ad7198112865408a470ac9121e53f8a2d0a950ad60ba82b4828b218c0a2446588ca2a021b6c36d15010a3e1478a7a88fb291c26040cf819e29e2137c21d04dd041e4a1810680871f0c02140598986016223dc4bb0e1911de4a48a8087d3144c540434188220fa214cc3c7053108be1a0822e8177020c05d41f3854e07ca10ac40104290dae1ee836a88c7292c344444f8f4a1b0a21ec3010f510afe15f8e16886322c4540442d803a0064105430f94f20c4418782db0d6a07b21b9c3730526166a167c43d059e074a214ca81144616ca212c49715a612821e6ca81079a0fe21f8ca4f15010eee0d08303097e125a1dac6e511310e4e2938392876715ec4484393859214821b0c4af0a490d7e1df88ca842f01fc10b824286b70b2c21f434b82d2149c4698904810b09b4042431987ea08cc2c782cb14610afe70c873b057d0b463a789fd0bd90b3e07a878c855f01141d742a988520594212861500d62062095c3f508be0fba042c0850481001e14f812b000d00a60f7802905610a5e17a81e995a207a2147c08504eb0e841b1425187ba17ca124ca470e9e186c44c42479502291c43787f116961fd2122c9fb086108be03e857c84230f6c08a42058e2e1d0c36841819c221a0c450868b0b86099c25b85b11d2a3a1406286f902e70e8c71041278a5614742f6410987ba23ea083c7ff0695040651b876d12c503de540874914460e0a057ca7f015e08ca05bca7f05ce1f8203ac089010e0fb2021c2930e46090a01fca61046500ee4318a7b05960512015ca4b09f2135c0218169005629ec0808a7515f612ac53c80310b8204240b9403190a20c0c2e0402b80ea010c018895f15f612ac4bd810d09ae13e45258863020e010c018895f15f612ac4bd810d04ea135c27c8a4b0056218c32e890d0bc214fc53c402b94ea03dc040823300f6069c57d8031095625ec1ad808910c601d416682751496006401580b700322bec01884ab12f60d6c044886300ea0b345258301007605a4255829103ae29e201dca750cba243447e858307ba00fc4ea803a816f08b403d8a750cba24342c189d5016d041e12281b1018629d432e890d11fa0f740838127034229e2093ca75121a218c32e8755016d041e119806d00c21d543f740b78f6a0a9c1084075808600c44af8afb095625ec086816909ae13e414987d30bd608cc03a81a114f101d607a87cb14ea075c53c405380a61562019ca7904661ad4056882c80632bec018803280771ed4153845680670c0c29f8a788063010c26b84f9149600c44288a75006613e40218a4b0062214453a82910ef100ce2c38089036100c6437886314f613dc2728031073a0b6c311403189ca218c53d84f710de049c16680751222292c32e88fb07ba1344015887713ca21d4298804304ea135c27c856100620a4c1488ac30dd20a9c53c81a10d6a00cc53c86b503420a2c53d822f06c2022c2da820480670914044807f0c1e08b42e68047076a0742018c4e510c629ec27b886f024e0b3403a89111496197447d83dd09a221dc4f288750a62010c13a84d709f2091c03f81a7016e13944318a7b09ee21bc268802b04ea01fc11681a710ee292c32e89e510ea14c42b08563006600ec01881f914f100c630f84a7091600c453c83b5053e041c50940b78466058c1248a79015a02dc0c08596848f218c53d804309f22412102c91d10590606243882c80eb218c53d804309ee135c27c8a750522021c1238145016601a403a412790de218c53d804304ea13dc27284f915f60f6c268802b024e12b40b9890500fe069c0c0822c82e709d443784e510c629ec27b83db09a200ac0e48a750cba27942b0856315f6292c14986e9054e29e40d084bf009a05cc24e41c9921606620c0c3010b7612fc53c412790ee292c27c84d70086218c53d8169020229d432e89e510ea14c448884e509ee21bc1ed82750ac2158c57d84ab024e0a4c37482a714f2068425f804d0b8205ce41280ab0602172c2fd4127820229d4121807f034e08140e641178c7208ca084c4d709f2090c3e9807f0859040614888be81ff29e435a823302e620b205fc303093901de04180f280eb0dbc13a802b046606f4495404394f20a3c03a804310c629ec03b404380ea010c1478afb0b821a1453d807787b60e4a03ac04315f621bc05f8a4b15f6158c2b084f909ae13dc13a8075051e010c437818100ee29fc0d084630baa066205fca7b0d0a170203bc86f097e068416684ab00ee21bc33585d880ef01dc25584bf034208ec43785f30ad619c433786f3113501de0de856b0ae6244c4848a7b059601dc080819880ef06f4026874f144221bc25f8077017e27cc05080ff10520d2a05fc1bd0232) (ReplayFast.packedGroup 6 0xbb2239c6dd1b99115e2ad82ec85f3346417c44519a3226fa0cbc19719e110c60cb8cf28017065c005430b8616177a1a8c30b19dd0bde17b835087b30bdc3224105820a0d421e9c9610d6d0ea62188a80870b12d453c436b8e0e29e219ec86f067907460e8896486cf1a945404245848a2a02168c2d115010d863648a80852b0a541b0428d82ea0a321a2c86f07b109d60ce827486572a042a08221068a0f4a16bc86b08e503fe07f8a7885830f4c540420d880615e20b0c00f02c1041e414886d020d08266918cad05ae33e4104865905821424106432793be0b02106c20d13bd0ba60828644856b05f4228429799f217a434441838e86060c38c86f5056908366798d050e6103e61b780f8841333e4005864f0c9a17a46728cf0840f08341038209075109d60bc863084df143c39242138b7a28ea0e4c9110cba183a0afc01304dd05661ee8118827729e4153817f052d03c61e7819881c7021c28e80df84362152006c015001a264c19540b9810e2152059c15d033a0d9c19389f0807b00f453d403f82ca0dba016c02d0cba29d201ec39d111100b6016889b04760f6c53c804d097e0b840e4402d87b61c5c53d80c1010e242c28e866f0ce20ddc32e8a4706721d54511800110ea20a401680c10e2e29ec335866f0ce20ddc1ed882910ea0004485851d0672244c1e2857314f20dec528804d097e00f40608a230e2e00ac53d866b0cde19c41ed8a79097e0134000890b14a20dec1e383c510ea021c28e8a4706721d5427484ed0a5e14e44cf815f017220c407180b30bea1b3410985f902b200fc42440b9897e013416a84d3027e02841c282a70f060a8c0bf813b105900f627284fd132623bc22b803d01720dac14f82a504661b4c30e82cd01bd00b62af851f04ea0e7430e82e914f2294402684bf05460c542fc88ef02b208cc1b7802d01e102ce53d85cb016600fa392c4b30d9a127a391c39301d608b20e5c71f03951aa614f82a50d51195632a836e8e2f1c5c04c8a788e2f29e40d080c107b6013425f866b115619bc32e867110c628a4170895f14ea14ac0e483fd095605941488367021a2722167c6c7059d1c4632088c08b37069c2cd42d5809a0b52363c10d086d0fce0158a4b0e6507a653c84c302fa1b1c150804d03d105660ac816d082a0fca092ca7b06720492356c7b716421ee22bdcdf714f619042bd46258e861f6c312456f8e7a29e2136c26d074215ba0e8c02b0d5903564f880d503a1168e2d1870d917a2a0231dc98b1b7e18ea363ca79009a130c36342578342095a239c75b08e51c2e0d089148c2329d430883ec8e0f013421540ff8342008c00f801b097603fa37fc65d112d1b8e2f886fa86fb228c1be46d995021e9c5a68a4281ef14ac28b80f706ee2a02204ca7f08121f8a36bca8110ba1cda361c1e905611aee1768dab0ab5195600e82db0bb513162558169048602241b94439818a10e2258c51908ed107e258841e867b0cf443184c512c10b8617086548d6f0e5431180a1125a1e0a33ac2e1097e195617f831481ab035453a460585421812283c5050c090f4e2838afb07a512d60d084b48aa324442a844c5873a29ea004c4c5001111ae32a8a7881e70f74407872501e5104620886e285db19d46df8dca85b314f43d6427b84f6309c08288c9134a0bb2142c04d097e0c5213dc27b18220bdc46489a505d909ee53c804d02d60bb44d282f7181e1b5c35d86d919ca086410e8ced1a4633e468089bf1a2e3434687828504f606842fc8199097e1bfc35b82d9093a11ac2b183230b151ade148888f006e1ada163ca7b058e1b0a36cc16b05da26943ed865114f21aec36c870703461bfa383c7c50eae1ee237fc6d70aba1b9c00a89928def0b3441e46f3845a0d0c4dc46e7897e125a172c2f705c91b66525865881cf039c0ca46d7801e005c4c943658cba276216fca7b01060edc1e28364856f0dbc15b82df0acd1b1e53c817d10651aee35d816b05da269417b843d181d1b0e011801d024a29ea35dc41313251ade68687f704461ada357ccb513a518163e8860485db086469182ec8d5329ec07e861485df1d843b982ee8d4b25040b3469590ce18820e0c0890381079653d885b03c90bae53f84c305d51a266828d1a8ce7201423f4445948e1112333c93114f5043e45e8339021d199637287ba8cc71d542f646618d760e4232ac17103ea07ba324ca471171190e53c804d14f205e426182b0858b0b1c162460f91f62d1447c45ef922217ba300c40302ce1802237c6090c1d06067638180855f29e40fc82ae88630ddc21844698fa60b3a05ac6f9099a0d5c05a42b7856e11a4237881a8c7329ec31ac5170dd909d653d808304e9092643a88770dca092230fc02b04f118360b38a7e8c030fd453f44399d0a1a3421c45fd949619ac37545fb8cca17be2aa88fa86c30f1c1b045eb804201da0b0c161002e264c28c87d2839724f442384ad0395176e19c83b90731113673d844d1cf90fae0bc83ea8bab14ac293851914f6218c1f8428d82de155414644978bf2125a0f7ca7903de2a9c0f845cd8e8623b2291c52300060afa2e5c0b30dcd119e19c84668b7714ac28b87f08b6f01040ca45b3925a14a2171c4ab05c512ce25984bd15150ef62fc83bc8b3708b42f8897e878329ec19b82c90b060f0430a45838592164226bc52b09ae))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc218864d066a0a5c4ef8457099e19ec4508cf9184e39ec53f82e5138a16fc6d9839f1c1e388437c87a3092221ec2668a370f21014602f8051148e292c53f8a81080e1574175836c80a329d402f812f0e9e1f1426482a7034229fc25d85b9122219743218050825f2a0402f876c80e71d3c3e284c914fe12ec1fa87771222068432e848900a30f6c02682e70976160418b83ab0bfe178404d8147117a014202fca750cba017c0398a81148e1d3c124861b1502291c3a78a7507f218241f6402f897e01341ed82a1015610ac318802f11ad01ce0978a4700e504be02f809914f60ffc1fe833900e6292c265855d132501ce3a183fd00be026453d84bf14ea19743e281a10dfe27bc2b884f706ca186c38c817f054e1f7402683db07da184448884f30b9218241cd85ef03c2083c25689b7135e127c546822b0262146c3cb405f94ea068402f84bf15021d3c3e284c9054e0abc5238c990cba348c29d8e29009a2a0452382d11cd6288c74e874f0db229ec1d18df71d8e303c1ec8cad196a0cbc218873d05ca27142ee800b0c9a277c1a481a1097e29d47038dab08ae133c33d88a100e6199c33088bd12e6100c01840738e9e16fc67c8c271cd629ec1d18df7148e381c6d58db3073e383c71086f9018a1f9c73784cd057a285c51b887b0f46175418f8e7a80bf068402f802b1465017e02f83030e69017e53a89111d3a068425f865d0f8a348c1fe85c114660c0417f8a4b0ac6158442f89ef06ca231442888fb054e0f74026836b0b6a02ac0ab81a1054e0dac1038e07181e0f646568cb5065e10c439e8c9905ca27142ee800b0c9a277c1a48dab08ae29d432e88c5122223ec1ee84bf0b6a0134055805f0b7e36cc23984e50cf633e40fd8c2710a238a4764812f1cf601cc51b81350a5e23bc26a4073942e103437c83570922133403982bc82af29ec30b854f07c208ec11983a5045a0b6c04d839480e701cc53a865d11f60f743e284170c2e22141f081c3036a08cc002834e82ab08b42c6815702a91a7e39f87410ee511d6490890711f51036703869e8743150411082590de5032e1ee80ca846b06240c885890b5208d423a83a1125a103234fc69f09d2383a34cce070cfe19ec70783a31bea0e7a274c69909d1054e0a9852f14251b8661e86e118751e8e6138cf91c0e1be424880c5099a3a1415e8691142e0b7451b8e95100a1bf23cac09707420e421fdc3df0f910fae53f83fb07d504be02684c30b7204ba319ca7f07ee18ca3c8ca170579119e2d18466826f21ac09b478d9a1e1e8c68641938046008448141898312062c2c441918322064c2c447878032006c48142d19502288c168477f9b5636ca3bcca47049217ca3b9c8ff041517466d58a170ba213a2361c6c30999144653d88cb0a221ad404183bf06c51dc619c83b907211db653f85cb05d60eaa3b0c9c5195a0c320f2c90903c91986282825f0cc1189e3a186270f2a0bd2333c26104ca199a3adc3d913a632b465a4753948e0f9c47c4749873e383c71086f9092203142668e851c3a1a4470582dd1bf63a544e6864707a110e670786830d3e10e223ec47d07fa0eea39bca330df6100c3d3463b8c7637ea378ccb50bd91a9651586f0887f1d3c54042b38e9e291c159412d825a10fa2efc72d107d139e0de811c898f1c642ef446f81821ec2225ca1d09d90e7e6d9839e8893112422582b0876b271428042b594fe151c15a42d990f6240a097c4e703f20b6208ac095025e04521cfc4730d490e6e2e4846f07690dde05282b083e30ddc2fb41318c62158c2b0833911020e7c1cd8201075e07c425981710262017a1f0c2a7012a208c1f0812f098d1cd61fe85c081cf035c073450b950214f4203850a85a32a044a082d08d432a04168846d10ee1a82223c219088d1cce48989008b2b03f42ca44b189622a02398c22d034e03aa21dc58f08751b8e43189f289db1fb4276427184e224d221cc8a10df210e2369cce50cb114de36984cc8a5b14dc2968a8a8c1b100c1fa860c8027179c7038e0a801f004c00781a50dc51cbe25581648aff29fc25d857e8e4b0c0c1ee88f68e2f0c0c48988f88e2312fc2124707852205a425581a103ad1c0e4ad895d108d0ade15b8a7e8c6b29ec25581650c691b7e523851e884305e436f8421113d1bd66da85d08dbb12ac4bd46d38e2215ea366c1790d930cec49945ff860623ea061c0c30bfd06be0d78a7881eb12ac07a413b8f1204ec3c346c39c0e25ba272c69909c91ade53c85b503f20a9c3b8882c8d4b13b434ccdbf1b8d19263358648879f17c41e7467987ba240217ac78905ea1a622dbc1230b6d10ee1fa843a83671ad40d982cb022210d217bc2f7130e32b417246678d8629e232cc501126a1144322c2710ab517b639e89d289230d344d5445388a612442f646318542209a1d5c5f90b0108c61188580874b1ad41d283ab119517d653c82011059177e2aa81c88b9714f4173870284a3225412886668b7b2a0429e84d48b431f0c375885f0e3a16822cfc5f90b3e08b22bcc6e50dfd15be52580ca85a70134169455f90162424423455b99f2270a29cc3dd0be5147e335853a8a1f34044f442b5856a29fa082c105130e32b450d45098ade2712193c00b0862193414b832683530ba40d444ed9bc22622274cde1131d13966f08678896b377c4c742ed8dba) (q (ReplayFast.packedGroup 6 0x19ec0d084ab1cf629fc02f8025034228ca02fcec705a239ac199808d1c521be40628e9d07923a347478481007e003c0cc804d07b61dd2024c1a1004a009c53f8a230e9e280437184030df50096013874f14fe288c525802b12e229ec1d18e071bee348c2f48cf9004a27bc60883d90016193c6d583350a3e1f6c2cc8b2902d610c414b89df08ae133c33d873d05a23a7464c86250f0216247358ec71cf638a44508cad05ca27142df8db3073e383c71086f90922133415e89cd1b7e371a012c4bf004e1d3c53f8a23149600ac4b88a7b004a012430d818307ce0fe43378337107214e40d08239030e100c168852900a2013407882cb041d009625f80270e9e0124525861b14fe00ac0c183e707f219bc41c8539034208e40c38403144625c453d82d10a52014401e85b5041e0f541e080250e2e08b436586ed02da20b2024cd2319321cf453f8a4b004e00ac1688e6b1d8e288c3a78971011a038402488bd1c5200c474e8c11195a017a024cd230e7a326452580270e9e29fc511802b12e20b447358ec7011a038402487c5182238a474e8cad00bd0126013874f14fe288c525802b12e2348c39e8c9905a239ac7638049054e13246088e9d1c5232b402f404980a2009c3a78a4b005629fc1688a2312e229ec04684ab0342034c060866f0ce20fe407b83e7007608ec01f804881a7009c3a78a7f1446292c01589711b56348c39e8c27193204140da89c50b7e29ec1d18e071bee0ba4218829713be0e7c7078e21064e115c267867b05a239ac19984bf095606847638e7b00a232b42da8e9d07aa38a418186f900be03146088e8512221a4408482dd1d2a01340728e8d01ce0aa406940e1804e1d3c53f8a23149600ac02881a10956100c200849309ae061c0de819f007617c401f809b09a502361c98a7a804f2a040a1840701c2023419c802714f502360468a810286101c29e82f0811b2a04046833901c2026453d408d950208ac53d81430ac2158c29e82e70b96023402683db09761604170859f092a05e42fa422b81320382103c6e50d59050e540814301c202642238a7a8287081c1158a7b00a22a0419c84bf0a3a050a115c09901c1081e3a180e1040e1f6c2fe4207949608246d58d23184e0ba439e8cad196a274c218829713be115c1038df7099e381c53d83a30cf612fc5408afb034212ac2b58051150203840d083db1d3a013425f8dbf14f60ce41d18df70e7a292c6568c2705d232d44e986690e86186c71485610ac636ac73d8a7f0f863b247038517007a083c153829f0d9e1bac2e683650a660dec337872b18221ad437287610a0e36cc1cf8dc71c1e388437c83570e92124473584cd0ffe1b5415e883f139a239c323883b0c3a144c2ca420f875e2634411420781320382102ca4b04f106d66138cad1435016629e83390f2a101c02c877104660274088810d0bf2138c02589ce81c32a0407085cb08220eaa0abc4af0531050e485804d087a0f6c45382e1132504be09784cc81c306840ab8a81028629ec19c80510a2e00f40d084bf07fe03842a081b50f2a012c35a850481c30384540866b14960ff40d084ab097e15ac23a8e290ac2158c6d5814314f6145c19c83a31bee01443978e7b14fe3264155800b1d92348c7038cf90c4a17a43a187db0ae208d4327816b05361ed419a843114821f1c74e82970c6a04944ef8913078a115c47d84cf1b7e249c33d8947066228647078e210df20d5c248868b099a0b7415e8e95139a3a146e380c51b6639ac13d843308e227c429788ca82af2a041fe86fa82a71d0c3ed829a82870384484866b0fb61d0c0d080510e5e12ac54083fd0e7a12fc2b58a330e6a292c2b1856102a60c0414d80cb0d2a150420283a114820e5c2fc82c102861d3416d83110dde14141d388ca82a7348c6d58c990556002c2f48cf90c9e0cd453f89090cd638a43ed874315020ff47648a4b0ade27bc23a87b50d7a1a544938c111b7e1f1c17b8cad066210c474e82e5052e27140ab89df1b66115c4a38dc709ca1aac3a18e7b14fe08143688687027227340a98e6b135a157a070ca8101c2068451941c399f216ba0a9ce07096a10e2070c0e100a22a0425581a114f60ce428b803d007e15842b1804d087a0f6c1ff8775045a05744f886cb03f607dc35a83c5151602540a941b58d8a0742070c3db01c1055e25885be81cb013425581a113b20a9c09f882301ca026c098c15d0bf103864848e9d09562a042b0856315f6292c7148c990556309c082843100a219a473d8a7f03421cf47648d231c0e36fc25f8735102215ac17f8dab19f20c9c14b89df08ae251c07080c1037a23e4098815d0b4616fc06989f11b6630441038cad09ca19ec51b87e9081a1be41ab8491099a25bc31e8dd30c8e064c182865681c306846d58d2319320aac613810508620144408829713be251c193845719f23a743978a4b1c5219a473d8a7f0e7a3b24703837b120628f4070865d18220d442df8db30d32371c4e6840d0df20d5c24884cd12de18f46568a3681c3348c64c82ab184e0414218805110220a5c4ef8947064e115c51e8cf9095638a43348e7b14fe068439e8e07026216fc6d986991b8e273420686f906ae1244266896f0c7a32b451b8c1113b21f6415380e1027d04c608289c5195a286a097c9e70579017e53d83a31c0e37dc6d583d90016) (ReplayFast.packedGroup 6 0x202c42d893f07fa14fc452868480f3002412384070092002412380531456041c026874305f601e4060889b0476197c38285f90f561e0c050815e80f30024026824705f60c0c07f80730c1e021c48980ef00f102360d086030d4a07f4153836a80a70024123843d0e86014c004824714fe06840468ec900560b8a046c00900e629fc026808d1822072418182fa811b36fc00482471b56348c0468c99055605ac218829713be251c039820908ae1d0c656873d05ca27142df8db309ca02d41d6862f0fb6025a05ac009048e36ac6d98a7f01fe36fc3a18cf900e632b439e8e2900a21fa406985d11b563a7453f8df71bf638440b98683016a15ec31e878700f1014e53d8a0f1016216c49f88c714fe0bac1ed834300a60eac173809b0731034e53f804d05d60f6c02983ab0eea026c32a408d8e8601cc04e8009048e0232057c7430e8e131c48c409d8cd61f6c375409794fe0df445780e880f310f4208833f080e170418c82ff00f1023653f853d01a501f63a18a110c361b9444d889880e7292c5238a81034228ca02cc1ed075e05fc153876280a319a46138d23146d012e1df8272809312ac0d084bf0df615ac52581c8805333e42f4850e804f12b424f402594fe24ec2d980ae802f221c6fa4009802e002415a4017804e1d3c523804900a200240258025011a29ec4a089fd08ce00a416884bb0342033c2a384ef02ae005c10f817b00b10126004881100a100a60138049004b009c523807314f600943e1804b07ea00240be85470976009c3a782a100fa2934335871d00521de41ee82e711e624c404b858e80fb0024408805080e70264012c07314f60144004802480e7068402582e3004e1d3c01586d8809701cc013807d0f861b7a00bc4bf034205c423581f503da012c070809d04a616340aa80170dcd03863ca8391053a107c1878313126101f6028802714fe01cc0468a7b07fe12fc00480e103421cbc3358a4702a629041dc80e7117a01f425f81a1013a098c12c825f0096166a03ec3910a6a09942a2866704b6012c2cd807d085e098407240e7948e147c3a7876f07e103960f783c7078a232a070ca7b095600ac1fe840503a208841de408d8cd61d3c36c802b08f901ce004881100a100960d080eb042a021c1c987230d9206f42c94009804e00943e186df0342002417180251496009c015805100e629ec004874f0c3602344fe80490d4224b4069c04d07b612ec1fa87770ad20dbc1ff80e509760fd43bb856906de0b9c1ed804d055a11643ba8179084617e424e408d9c5201cc53d83a31c0e37dc52582091a46309c1748cad196a17b4218829713be36ac22b84cf0cf6009c0158ec7001212ec0288e6b07ea109c45080d31cfa1ddc3458e9d05ba3a5474280c50df23884707839f0b7e0f6c1ff804d01c20ffc1ed83f5097615a423081850a860fac0a5848b094a06f404640e186de0394012807314f61f0c00484bb004e1d3c02883ff01c203040de81790b41038602683db184e0ba46568cb50bda0dec07040e58eea2942070c669184e082c2078761054e132460840d380e629ec5258025004e1d3c30d802b00a20024511818307ce11b41fc866f0dd6068429c883907fe013432181bd03e60bba046c4bb07ea1ddc1bd82e7009a0e2427d899f06520c8c119407381320092029c92d0a7a290a012c025034200241714025804e1d3c0298dab0fb616640398a7b1bee034c02880271496014c00480250e9e1f6c2cc807314f619ac0a9843d07b60b9c0d083f50e5e29041dc808d021e24dc1e9817f0afd034e7148e9d1a4632641558a4b004e014c0b5832708620a5c4ef8457099e381c1d1867b13de30440158ec7004a39f439e80091cd6109c450868b05ba3a5474280c50df23884707839f0b7e271465682e4811b0b9c496879d0d9a0ab2039c66b0056292c3a783cb026e077435f405f813624c2029ce9d00a629ec1d18e071a461cf464c8c27020a292c01381b5138a16fc1558431052e277c6d58df7073e383c710832708ae36cc23984e50d320144334802b1d8e00942f48cf91c5202d415e88c300e6258c6088cad068d014e52580270e9e00ac012800900a225c4431892d07ea242452581a1095615a423d803f060613d447c80c106f6046435a809b13e2057417f81988093292c01582d0804b068400482e3004a29ec013802b14960b443a784ab00a20684397800907ea0b9c1ed85d50e0e1c9c49d83b9088602541c74025804e068400482e310c60fca004c027001200943e186de804b0124013874f14fe00240128a2300a219ac523851f097e15c40a987c7004e291c3358a7b03421d3c02884ab02ca290424f84df0772100c1fe830312e6237c376861512260b3420c88fb08ea072c0e6892708a6089401c40498342009c53f802514461d3c5238971146500260138a4700be29ec00483390119002604680270e9e017c53d8a7f144601240c180250c360f9c29487c3005a20e429c80270e9e06841fe8051007a29ec25f83ff0932095c004804d09ee0dac25487170156103c10087590dda06f40298203014a093c137408d804e1d3c024802514fe060c30d83e70342061c20186fa80bf0264024c04914f60e8c7038df71a46309c1748c99020a10c414b89df1b561cf40288025036a27142df839f1c1e38842f48cf90016193c19a8457099e))) (q (ReplayFast.packedGroup 6 0x1fec07e80150dcd065603e8001148e00244378a7b009616ec53f804d097e1d3c070819514f606b40d586c8832b1c3c383835a827313fc19f84eb084102ae0d681ab0d9101f60008009144a29fc3a780e104d221bc52387c314f607740d7802b121e01f409080ab054e20e436787b70cde1c64372855503c607941ee892311c6046438f80a103d102ae02687fb037a065203ec00100121d3c51281af0056243c52382690f86068403e82a710721edc33787190dca15540f180ab1246238c38f813911761e22055ca47107219bc15387b70e321554367886f14f616ec07087330156048c269838b04ba1f8a055c4bf03a101f600480010e9e012c53d80e114fe0774523886f0b7601343fd81bd00fa02aa0f4c1390f110796399875883a31ddc37640ab809a12fc0558a7f06b629ea0d7c0e714fd05ce01683a882e30e04417837f0ad21ddc4f5415f8cfa25e41998172823b04240b840b182be099a000c00900022a0453d87c30e861f6c05883ad067207ba058c87110da081a000c8110f861d0c05883dd023a00040d786cf06f506be05883dd0002013404a882280032a0453d833903a2012c0048a2b009a12fc058811d035e189c0bb869f0b5236fc3a18c2705d219a45408e2914f6145c3e18df71cd607b415382a5119a1bac1b2861b04121c64656866f11e2226c60886771d3a1abc0008815064a14242678dab03ca00a4302844b1b6607c46e38561139a37ec1d188bb0cfa25e402c878311421be410080c50c2a03dc166826712a203c44be81e90b6107b60e8804b001228ac02684bf016204740d7862702ee1a7c2d48dbf07ba17a461382e919f2002c3a18a811c5229ec28b8df71cd6208c0508287195a02ac43f82b10d5e148c18182ff086207246d58297182219b419285090cee00a40e584cf089636cc33e8dc7114227346fd89790df2031474e80f704ce03c42d88e9512ce39ec22687fb0892167c02b82c083d339ec38941af87ba1d0c0268a7b0f8606b40d581af08de123404d8618823b2a0452581a1146502c60048743150229ec3e180b103d2047415386ad0dd6186c38c866f0aaa1df439983390eb1047605881e90242013408e85a303d9047605881e9150206840908021003e006402683fd14f6002408e82c90b5504763a1861b0f8607b4438886d0efa1b9411d846f023a08b42fc87a083db17cc060819483d302c4004874315021f0c53d81a103d20a9c3568339149612fc26f830316421c6438d877d0f3e1d620f4ca8107fa068452584bf09be0bfc058804d14f603f419c84bf06ee132a07ec021003e006427386e681632a0453d833900121d0c25f804b0f8607a4153829f054a068435687190e361df40f786eb0cde226c2aa80010ae607c43838a810ac21ccc54083fd14f6145c31c80b1125e0fbc25280fd045107a625f81ed03d20abc3a187c3035e118c2db41e99502013425f8a7b0a2e07cc53d8a810a2e01340f6800903d21d0c3e181af08c606ac0d68a7b0c32015c16941e983d20b020f9c0ab007a08ca0f8ca8107fa157423241ef95020ff425f8a7b1496132c4778424830b052c3bd85b101e2061413341ed8012013453d84db03d30f6c1c5882283cb0ba421887610bb9077e39e86ae83a32a0453d8339150229fc53d81df14fe160418081d083bf2a0453d85170a15077617f879883a315842b1804d14fe12ec1fe853d05d60f6c30c8777056e1dd20e5cd230b7d06d60a18e0b1142051c0da41bb9c1606244e040738e7a01ca0dbc67b1432228438a81b58d161be44ba41658d1e05920d9c79b01e106a638a8172830b10740c1c68f018a109c73d417d9cde052a0bdc1431c16228409b81738d161be4084896702e3099c74a815e82db228437c868b12ce05960848e9505fa057e2d8810682af0d343464155869a3a1a062c0c50d19052e0628e86828f384471141439c1e19fa09bce0f1c45002e005864e825b002c326410f8c961932084cec70b85041e76384b681ef3b242e140f19d9212da077ca47150100be0178a7881db06ec0d940598a0a0162074c1f11501039e0d082e281cb079453d40e187fa1832069c56102ad02d62238a80812f19c4146409385ee0d42046c523057e1e4c35b407d824601040ca4079825a2222039c1a913a501be267867c80a72a0451286d68097014c0398009016a068402982a100e6002403c82b3020e2a04117855708d612fc21e82b906d617e40cc858d067e07ec0fb82c504660dbc0418093012e034c41583bb0ad61d2c2b1856100961f140a38369011a0d7c139404b836e06ec041807d00de012c3e440d38392183c25f81a11212244c03e84a30ac615840468510816b29ec4008810812f19ac06081de811b0f5c16f80c7050901f60dd81b701d901e602981e914fd014e0048247012e0024123807300a60724181873480a700240298073048e041c03c885b07fa14fc44a889b0476242c2fc40798012068425f804d00a628ac3a1807300f219ac31787db05ea1d9c3da40798012068425f804d00a628ac3138743011a16246df8dab1a4630441ec873d0eb610c414b89df128e37dc50c8073041219dc51e80791cf63a741598ec9020e19a467c8cad1c52309c3b085bf0efe371c4e68dfb1c2205cc34186f906b21244266857b0c7a014464c8a1100fa226c3af862d0ed60bd204bca7b141e) (q (ReplayFast.packedGroup 6 0x18f20a5c14b1049055e0158a3282ab065c096410b9cf639ac22587150df2259c3478a7f1502146408580f7047a099c0a881b282a729d448b86130d820dca0a8c17709b21f4c14985c482970a4c3e581d2827339ac4bc86410df220244b38e6f00531a3c3bd802880430b946728659013e0084094cc2719ca36ac6d98dc70ba213a42e380bd139a30f461d823f02521622098ccf9181e0b946fb8a7b1b7e309c672865900a6287427687e9030104ae6e380fa823b36ac6138e2900a6230c2e8812b1c52179c6df811d02bd04ae703804b0d2e05ea08ecdfd015f309c057410b9cd6112c6d987151b8e1be401289671cde1a3c40480f71c16099c6fd80f1139a16c43c385d282030b5c1e640bd9b5636cc6e380bc81fb05d40b7865b0bc5034e0b4846880f3069c03c40bd817a285a057c053015d02f64e682d9042502be6728c0f14ea18f40578191047e215c35c40b38b52063c0f540af99ca18f40c987871206223c05740b1943213b40c98787111e24d2057c87b058502ae61e8c3b10f61b6c2d4407d99ca120c26c842d00f9027e3f584e480a7339460782e51386014c53a40959cde1be4012409393d2191417c408d8dc219ca029c101031a014a041c7150df20d5c31f83531c162024738815500d6109a03ec9c30e52258a035c157023901960f5830a80c7196449a830d00b32014447405399ca258c339821280a305443e4404b9c0e0e8c010403f9b661a64206816c804319ec0104029821202c2005c6f90e8a0d5c34789fe80030024000885b00162494342802900020024005892510b61a1439a40298f4e100c29f400b8012000400580010132012c25581a10e6e292c397804d097e002442d83fd0e6a225434280c107ba146436e8707052205a44778a61046600fc040824d023100967358184804322840d4400b9502291c02940018012000407083fd087d00060008009004219ac49281a1095612fc03c856b004a1a9c005860f0032244c31a400b8002068425f8a7b009612ac2b580790e5e002401089250cd6002c28b86a700ca155c11940258c922a02010c8110017000400580090cd618bc02681a1004a28ac25f805903f2012c03c8743111a05fc1c2872f0956249453d843d021627bc2e085ff0d46244c540802100ed002e67c800119320aac2f4800b004a0024515874300961cf46fb8e6b184e19a40828431052e0144523886f034212ac39784bf0ad6023474e86fb009236ac0158e29182219b40b383f10126253c4a689f913ea00a444d86bb1b7e133c4a380630d0e265c50c867d1142348c2df877f195a371c51b89cd0c7a37ec320897906aa20240628e6f0212052c3bd80b080c71d0c00488f70ae20dc2028c00100962a040d084ab087a12fc2b5807900423a742e086fb0ac601ac03180c114f6000400c8a81009600240e481a10e5e01dc1e28e291cd600945158743097e02346fb8c990556309c0828431052e19a46088093005233e42f4800b0692072c17684cf1b560e7c33e88a11b66034c026873d195a014450b8dfb12f21be403e8a7b0032012c00080090392068439783db013d01f673d89670d1e03dc13380f10b623a541e8829f03ee10aa031c01900022a0453d80090392034c28b860f122601f405e833900c501ae0258001150212ac21e80210b820bfc0d0872f06de12fc53d8517009a00940048a2b04661ad40598a0d037a0c1c08d80a100b1008653d851700420194059833e80c729ec04184ab03420134035842f0592018c1df83b7033205744f888cb07c60a94411407994961bea032ca7b059601e2012ca7f07ea002401289250cd629fc032886f0976068425585d880cb2a04012866b14fe000403281a109562904102815280cb000453f8a8100120094492866b097606842558205093a176418185a30c1e244c31a402594fe0fd40008a7f004a28340fc8123034212ac4f8815d009a130c24e83070eea17e2012ca7b009629fc26180650e9e00244378a47034212ac2a5856b004a008424e80490c3e159417f83dd013e03040de817909ee289404a409f82420084255804d00ee208408c83c7078a0a7c152808f026204aa04ac009009a29fc26180650e9e21bc523846d0eca204445d813a80fb007c2f5406594fe000453d804b1502145c26181a10956034c21e807d0032283401b81f901660ca419689a3067e14b40ee84db058206f40cc856300ae117c032845880fb29ec53f8a81098629fc319853d11160f6c17385db012a163a000c07d00021a8c004407d80fa0a8402683db013e208a03ec00100fa00244378a470e9e288402684bf0c3602ac41c81a107b6208c05082f5015e00ac51940af87520fc43b4875e815721bc523866f02e501f640880010012012c53f84271cfa12fc3a780e1184e0ba43348a470f8637dc7358d23195a082403e81950e760484055802b1c5202bc6088073064a142474e84310bba00a42df82ed099e36ac1cf867d11421a2c0848267020e16c474a89670df21c541c0882f02e203043f740ab832a1cec03e8001148e08246568d23009629fc2138e7d097e00243a780e1184e0ba433487c31bee29ec73580fd00fa02ac53d40fd9b5603f415386cf09923a742ae849902e230447148073064a142421885dd005216fc22b839f099e19f438a88a10df2259c09c816481fb0134004874f01c2) (ReplayFast.packedGroup 6 0xc32003c1f70516001a010cc27181e0f64672819714ea13c4344802100e600963c689b48007009454080030a7a29d41fb8a7900932a0405e85190a7e23bc09c40459b7e36ac0028db31b8e309c6728c0f01f6012443d830a804b29e453a8003008a0092024cce5181e0bdc6768d011b5629d402c89cd06160644059404590c622b418183f50a7d0096001802514f2012453d4025804a000c53a8a79008a007400c84c302d21ad425581a10eaa052a024ca8107ee11ec47785bc804b29d40128a8114f6000c53c83f5148e0f6c293831f0062012445e8936804b29e4001834104620fdc0248a74801f1714380829300f9000e53c800f004a000c00bca810a322bec10a832b0bf214fa001c0030fb629d43298e2900ba381c67c804b122e00945408519001e01946d58e7b14fe36fc53c8e6b181e0f646728155032e3a7457d8099034214fc6918cad02d63264477848b112a0cd41728ced09e205a439e895f0dba054c04985010cb2270c08681510d76251c6d9809f00b2034c27482930dd206d43a88dfb002e153a02ec04b00ca000c4a58a74809729ec01280b5181e0f6467281551b560094540800f1a460cd453a80030ca6244471485630ac22bec74e8df714f614640328e7b14fe36fc53c8e6b032e33e40148c9902d21cd425581a1009200c417b88ef1302381c2d18ced09e20e8c1f48d0113be227435d8947147a023433d815111421ca449a810a80531f6c53a8653122217f424287b30ea217bc34e4025801e00ac53a8025122e01940018a7f0ca6218c2a980fd0201009600186a314ea38a43288df714f601946d58e7b14fe36fc53c8c0f07b233940aa81971d3a01740d08025000629d432880650fe5009664c82f719da13c43368d2313be1aec4a384cf004a1acc10a852702d2160c0d084ab097e085c0e981cd010a0c742fc80ed063500967358a7b0746381c33d88a102d237dc6df8cf90d66340407a80b10e2a012c37c84830dfa259c0c487f7005224d40978e6e801f01940018a7914ea003c3ab802515021f6c3d781a31465009653c802514ea000c328807e804b303c1ec8ce502aa36ac691833514ea000c32880651222154c3518e2914f6149c53c873d02d2003c3ab8e7b14fe39ac0cb8e9d00ba1c2c2c18303060217fc2a884750b3a249c2988cf9193232b40b5853b0f820b9467684f10f9e14044e1809306621aec012408999ca27343f4878708fe18da007c36114f229d4001865100ca01fc53c800f14e901fe38583030889003e53d86510e16003c2fc807f0d66241203ec0890b9d019653c8a47017a2a0202ccdbf08a21d7407d403f9c161e1c4e040259b7e251c228809f1b6604ac01f402187b233940cb84f10d12016403940039b7e36ac53c811b023a0b5453a8021004a32640328947181e0f646728197184e0414278815506921aec54080bd1c5233e473583fd0062348c2d18005013e1a644508a81097e12ac0d081310ac615841fe8e9d0e6a23bc001402592222a0405e865d0b921f2c25f83fd03421b74255885f0ad60b342ef40039b7e36cc6e38a810a3211dc67c81691cd633941f4800310f61fdc3e9830b0516258c07d889d0c7a10343618094800705a45408519027a371c73d8a7f1cd6273420686f912ce00943478e6f01ee1b0c133863d01e216c474a84790dfa04d4001807c827b240c44e82770a9101f6184807c823b29e40108a81017a29d428c811d0432150409c411d9cd638a408d8cf91a4629e4010811d193200140328dab181e0f646728155066a1aec6df8947013e1a644508a75150202f41fe803100422a0408d8a79097e068425581310ac615840b4898107fa168c6df8d23193200146d98dc7017a38a439e8e6b1d3a1cd447783e9113a273420686f9004a39bc3618cad015d04e654083fd0062168c160413195020ff41b088ef094502f652580bc823b29d40608a810f9604741f683fd00621b7442f81bf059a1cb42d686e4811b29ec6fb83a3036d01966728c27020a33b467c8d01181e0f640cb84f114ea27a417c808d061500166728c27020a33b46808c0f00ca24d42288005111e2014185411d87b62a040268a4b097e0ff41b082e10aba264a049cce50a02024a08dca7500422a0453c83fd009101960828ced181e29d4680893508a21e34032411385b60cf202ec1a102ad008653c81a114ea197408d802114f2291c3aa816914fe013473d83db02260a9c15088390dd2348c64c80f5195a04742ea805c823b303c1ec8ce502aa36ac19a8197184e041427889df08ae36fc4a38a790e7a33b41728659013e33e40298db51d3a39ac37e811d1c5204c2089c4bf148e013408988210baa026c1d7887f0d6a0c042fc8a61079d04a607080488237055c0d08a7880bb204c02e811a817b0684519405d80c20174120402194f206840ab84ab097e1d540b4804d14fe29d452385d507b6052c01084030062012424c843710c622f45308a7b0d6a0a3c268814d029e199c09e84a1090e13742b640218182291c53a891114f206842a98e29009a05a43aa84bf0956052c0fa81f902ae3a7460783d919ca05546d58d23066a1cf453f8a23184e39ec6df8e6b032e17dc0c3890f14f637dc43b8e07195a15e41d186f1193233b427882e513be196422b8947013e04a434c80bd004222846fd86fd090604e443d81890b8e)))) (q (q (ReplayFast.packedGroup 6 0x29e417486f0808b3a5c3c2402f9d2a1e12007ce9d01ed002674e8108800b0a4c3d8400394ea000c017800514960724181800e800b00bc00488ef0009002653c81a1097e137a001c003001229e2017c0050eae29d4540802f10de291c300803114f100be001800914f1008618080210bf100a670383a30e2900860528408800729e40028003150223bc39a400394f201341ed80030042218c53a8911000a1d5c25f81a10cba291c2f08045116e29fc1738314804300a453d83a31c0e37dc6d58c0f07b233940aa819714f232b40ef84f10cda348c4ef8457099e19ec001804d19da001425f81a1005e326439e82e50a021b4c1cf87151c521be41ab8e9d008a095467c89c3004233946568c0f005e32641728a790e7a12fc53a8005034201346d580291c0e38a45238d2314f60e8c6fb83d902aa065c0ef84f10cda277c22b84cf0cf633b4369839f008a095467c89c31d3a140432e83db12220b9c07f88e91b7e01642f08dfb117a020c49b80af0d6605a402e402194fe39ec2bb802100b22372022c21b043a13e427e8496805f29d453c80050eae068425f8a470cba01341ed8911000617243e58053107214c4375860709ee08e434d80a50bf2045443f4029800600143ab8a79005229fc1b388ef0e6900a653c80050052086c10e83aa8053091c0014025950201242c24005800a2a045238a7514f201fc6568a79000a29d4488865d008a01d40048c0f07b2077c6728ced086213c45408941148e154c39e802f19f234040258c2700fa01cc6d5812d0cda38a4031802914f2303c1ec8cad03be33946768d010e7a348c01240299cf63a74014407f80061d3c004886f0c0200c203ecc0f14ea024c4f4830d0f1a04ca014cdf71b56115c2678e0714f60e8c33d8dbf000a2a044a08a230eaa0e0c6fb8577148e36ac6078a751b660e7c6e38715005223744ae895b139a079c0c480ab085202245088c9880c7011453c804d14ea19740028a81148e0f6c48880751282288c3aa838311c201cc53d82e70b0224dc07f82a306060c84381404b94f2303c1ec8cad03be001453a89110cba011403a800919ca33b40178cf91a022a044a08a470aa6061c43b873d0cca326417289c30096348c228404b9b56001453a89111502291c32e80451c5215dc4a0807314f637dc03a8a7900121d540d08a23024e154c0c388771d3a32b4607866519320b940258a79150216042ff86b30d3a1312025ce7b1c0e0e8c1ec81df086204b467284f10cda33b439e809308ae133c33d802f19f2270c680839f0e2a00a403188dc805f29e453a8005150201144a08a230eaa2444523865d030e238403a800900e629ec09381a1005e29e435984bf07b6012a017ca79097e0134333802e80eb2a04437822706cd01ce5408863044e0912025c113019e0eca022ca7914ea00145408a47008a1d3c004886f0c0200c2022c003000a2a045238a75008a29d448880051502291c32e8a7914fe1d540d080ff009a0f6c001824709760bec2f088bd126e12ac0b4804b063101ae039817c80bb03d418c405393661ffc2d64049969611b2022ca7b0b0e182c540886301fa140a014c6f906ae00863a28165149601aa00bc33b05e500160028a750e8629e40948008801f29e425f8afb07a9002e35886ab0da1001653c805d009a12fc57d802b14ea32b40028cf90cce0122002cce5181e001402e809919320bdc6768d230e7a0b9432c8dab1b66002c6138a750006292c4058e290ac6158457d802b1d3a014c50b800f19ca303c17b8ced0e7a0b9432c8db307b2065c27889df08e610340aa833508ae139434c8c2700a6000c6df876d015e15dc6fe807d1cf61044118400f87b6013425f865d03920da418188a500fe0a141bc80e5070e14ac160400b94f20174015800b19f2005a005cc0f000a026464c800b195a0b92005c00300ba292c0158afb1a46001453a8801001637d40108a7f0aee39ec60783d919ca05546d58335032e026464c82f709e2277c22b84cf1c0e36fc4a38ced1a0202c40a181a10e7a156432e89111c52158c2b08e9d0cb2270c6d98059081a37ec03e896302d214fc00784ab08fe0c0c2ff81f908ea035449389ad0bc90086208823080170174525800515f6068453a865d122205a429f84ab006217fc443869d06e5001653c80850052000c02e802b14f62bec2de8a7f0aee39ec05a8cf91c0e14746918e291d3a292c01089df000a12fc0d08a750cba244400185c913660fb437f807503c21b9424e81bf0bc1001664c8a7b074637dc60783d919ca05546d5833508ae133c33d8045000a37ec46e839f00ca002a014c00300ba00ac53d8afb010a16f453f85771cf602d467c83a31c0e37dc60783d919ca05546d58d23066a38a474e8a4b032e00a46df8c9905ee33b42788d0113be115c4a384cf016219ec38a86f906ae1a2c07b826701e216c474a874511ba016453c8ce519f2303c39e89c3195a0b92042ca7900ba29d452581c9060629ec57d802b00ff13541ed8387050901d603a81c5038e090a03ece071c161be41ab868b0a3203dc13380f10b623a543a288091c2e386439d83b10df20d5c34580f704ce03c42d88e950e8a1b0c0b4813d0c7901ce320857c80cb0e8c4bc40639a460162012cc2719ca303c53a80630cb2009449a405d9466068453c404b808207e40a54025804a) (q (ReplayFast.packedGroup 6 0x29ec04381a105220aec52084ab02d2149c376803d077226041e383c50dde116c30a805f0966106c1ef849f029e1342004c003000229ec0438df70cd2339464c82ab032e043c0d0873d052238a401f80211b5600bc735800f01a60aec29081690a4e0d2c53f8d23048233e419a802d0dde223c4b6873b00e21a2400589df195a309c22b8a1b0092028c014839f00a6228400986f9001201cc29b804501c2266c0188c10805b000c017807b00760202005c7db007e0084017802d00161e2c2f988070e0a014440b85fa801b003402d4057801a015a010c00d004102260068092804b00340124085801a03a2041c00d019d020600680bc80fb0034123403b801a00ea03cc00d016d01d600680b480df0034059406b801a02c2033c00d015d0196006870c80c700342d24059801a1492028c00d01590116006806280870034055403f801a0f9201ac00d013900be077800c802300d4001400d800601140088a7b14f2038c00685f90e690046001804514f200bc0d0808d09560a440b481d301d600340088519097e013439a83db05c223bc2cd804303b2033406c813e805f026453c40118cd629e425f83fd008a14640d08099011a03ac54f8169001a004425581d3017e032c29f88ef05fe00bc2cd804b03b60b6c01f4011808a0ff4006807905fe0042025c6b5012100fe01f82a3022212ac22040138026019453d4049995a012464c8a79195a1cf402c404381be066201fc0dd02060a8a004ce6b02fa060c01f8008805f02045054029873e01ba007c00100ce0fd453d85270e4e1174069808900060a440b480870482018403884ab051206844c080d501ce003c3868063085e0144315400f88f6000c0008dab19ca32641558197025a348c19a806714f6021c148834b19f20fd415d852101a6010c34489df08ae0354044887b0a4e1c9c1e181a1095601ec6fb80ef1c52109c735873d00623044042893501060294450802f075a36fc014804b0df2110c007402f8006021c148834b19f23044042893502d2149c1208e6b19ca309c4aa80a300a625e437c80c5001200bc4cd806a80cf03540778003052205a448480a900ea067413a8a410eae0084236852b08f60c7c181807d09ea019c06080b080eb03540548003121203bc072847b060603b4090808f00e903b600180d508f62424054830309ea034c25584bb093610ec0268a6081cb17e423d40d58006000428c8411001a035203ac62111f215cc060815880cf0004040806700ea018408c40d582d2000c23d873101921642069c0030e0d003e7358a7f1cfa109c00740a59bee29ec1d1806e808734343fb82230085028e672888f04d6070a036c2b101460294121405d94f6021c14a8149078e0d8a011c29103f2278a007c68b00ba0026011800f0011019e033806c80ff2514270402380fe041c01180f080fb01f4540402180422a02049c0931501003e011800e819f070454040bd841a2a0201dc03b150102de0a28a80816b236454040b3903e2a02058c4c1150102be41c8a80815b21d454040ab90ee2a02054c863150102764a08a8080fb19ac43188948087149c401402d8fb618a43c4402b837a03e2011ca79009a12fc1ed809d00fa000c48587550132024c5288a7b0a3a008c054800300fa29e4015809914f60ce428e87550126291c1ed804d097e08ec20a82eb0436143401688390146208c021837510be08a438d8a5b06061d4a054c1bd045a17e41bd87cd046609fc092407d800629e4000809d12160a440cc807d05d6038c4558a7a813b29e4015841305fe1c4203ec51907fa05840d28003052201f2022c0450005024614881a10b2e045a03dc4ab02d21b1c393405f9196017a03ac24b00ea0902036c06d1026092c03ac52b0eae11b2031c86f150100561ed82848023291c5258a81002200542c6871114f1017e2c589f080b72a04010866280af2a043aa802110c6291c012405594f2008e0008022806702a400080ad0a4e0902000c0010005008e00180870a4e12fc00fc023003e006c1488163034200cc1204021944629fc0108a790b01008652380030042000453c402194f2288c53f892d144a0fd403a84610fc6008402a82e700062ccc0bc85f900ae026402f8a7a80af01ec24d81b101220d144c140219446289449680208097130c18182e702d2075c02582330b1e10d4165810300c629ea025c081013a204c025402194fe0b9c010805700b60f6c1c6405f87b6017a04ec9cb00c2234202ac0ab144624b45128403016e276c4eb80af07b629e453f82e7000602742fc8055016219ac1b7809b09a502c6128809a815f288c53f8a790b0102ae53c8403144629fc173892d0ace130c1738111009a0c5c1ed4063921219e4031409f8046007c0ff819a813b29fc25d840b10b102564d48a0c8127291c04e408585ee1c244de8ce5010a0b92046c4ab0fb10226293831e810b000465540839b560e7a006c5190019012e1818725018203ca022c00114f100fe017804b008900a6014803e80ff0bf45258266807f1d74703807f0316381c6fa8a7b0e2a04dc01f851480ff37d41cf875d1bea29ec38a8137037615d202cca1b00b101f62558169059e1c9a03aca7f0972175a039ce070746169a009c9790026051a031c04d062d01764b3802e80b30ed4138855b08a1014e37a863a8097109c73d87388093) (ReplayFast.packedGroup 4 0xbc53d8087004e0f6c50680410246006c00c803f01ae12fc21e832105c208b404d87ef023e1a0437b86a8801b000c01b801d003629ec043829106ba00ac06380c90029002e34986750379001e1ed8003000e00440008a7b001a002403e803f004200bc0128065010e01541dc823310fa02ec1418937003e002c53f40279226153200fc00314f602ec034837b01b606f2008c003000229ec006802f001201f401f8021004a01941ce8079058e03741ed8395013608b40cf8047091e2982006c003014e02e2003c003001201f401f8021005e00940328a7b010e001c1ce8079119e0b1c1b1805d059a03741e2800d02b60f6c1ca809b03310036001803f004200bc012806500fa188c000808703420a4446a8241028200340fb88cb09660f7c0a783950776009c05081b9089e013409d400d8006068414881d503a612b401c83030029001e0018009007e0084017802500ca000453d808705220034001800900fa00fc010802f004a019453d81a1052202ec003807105020a3c034805d078a12cc0088003024209b405d806100e20a0c0328087054a0f7c49b8a7f0016013441140119196017c2c581cf02b6088c24e801101a21e3c390400d8466012c01981630186129c2578455013e090401a801f04fa003425e808b0f9201d2009c0030002))) (q (ReplayFast.packedGroup 3 0x26c528806d04590026003803f004200bc012804300a215e40d0805714f601f401f8021005e009400380090476122403786ea8013000c2c082ff037a002a003c03f004200bc0048007004a01f403280128017000c14883ab00aa27dc1ed8016800f000c0008291000e19ac32e80c1001229ec49c80870342008415d84ab02d2149c29089810482074c01688b503f61bbc1b7807700c20fec08c4009800e19bc338802f00ae02140078a7e800f00fc010802f000e018c035840306061702003ca7b0a4e000c004803f004200bc012806514f606841488007006e02540918041004612b425384af02b60f6c0058003001a) (q (ReplayFast.packedGroup 2 0x1c04c8a7b00aa00040028527010e00241ed804d004200bc1488169036200b4120836f046601841bd82110182019a004c007007e0222002c003000e00fc010802f004a010c02886e500ae29ec041800914fe149c03f806f00b200140338237012e002c003803f0111002e001804f000212fc1ed82e11046) (ReplayFast.packedGroup 0 0x53c80d30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000088040000000000000000820048090000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000088040000000000000000820048090000420200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000088040000000000000000820048090000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 76, 79, 87, 90, 101, 107, 174, 183, 187, 205, 206, 219, 234] 0x40008006000088040000000000000000820048090000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
